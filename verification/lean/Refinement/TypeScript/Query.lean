import Refinement.TypeScript.Source

namespace OpenASL.Query
open TypeScript

structure Hook where
  id : String
  query : String
  layer : Int
  priority : Int
  condition : Option Tree
  apply : Tree

private def number (fallback : Int) : Tree → Option Int
  | .node .absent _ [] => some fallback
  | .node .int text [] => decimal text
  | .node .unary "-" [.node .int text []] => Neg.neg <$> decimal text
  | _ => none

def hook : Tree → Option Hook
  | .node .array "" [.node .str id [],.node .str name [],l,p,test,fn] => do
    let condition := match test with
      | .node .absent _ [] => none
      | _ => some test
    return ⟨id,name,← number 100 l,← number 0 p,condition,fn⟩
  | _ => none

private def insertHook (h : Hook) : List Hook → List Hook
  | [] => [h]
  | x :: xs =>
    if h.layer < x.layer ∨ h.layer = x.layer ∧ h.priority ≤ x.priority then h :: x :: xs
    else x :: insertHook h xs

/-- Stable layer/priority order of QueryEngine.run. The registration
    list, absence of suppressions and purity of trace labels are premises. -/
def sorted (hooks : List Hook) :=
  hooks.foldr insertHook []

def run (vm : Machine) (scope : Scope) (env ctx base : Value) (hooks : List Hook) :
    Option Value :=
  hooks.foldlM (fun prior h => do
    if let some test := h.condition then
      if !(← vm.run scope test [ctx,env]).truth then return prior
    vm.run scope h.apply [prior,ctx,env]) base

def dispatch (outside : Host) (scope : Scope) (env : Value) (hooks : List Hook)
    (empty : List String) : Nat → Host
  | 0 => closed
  | depth+1 => fun name args => do
    unless name == "query" do return ← outside name args
    let [.str key,ctx,v] := args | none
    let active := hooks.filter (·.query == key)
    guard (!active.isEmpty || empty.contains key)
    run (machine (dispatch outside scope env hooks empty depth) 80) scope env ctx v active

def evaluate (outside : Host) (scope : Scope) (env : Value) (trees : List Tree)
    (empty : List String) (fn : Tree) (args : List Value) : Option Value := do
  let hooks ← trees.mapM hook
  let host := dispatch outside scope env (sorted hooks) empty 10
  (machine host 80).run scope fn (env :: args)

end OpenASL.Query
