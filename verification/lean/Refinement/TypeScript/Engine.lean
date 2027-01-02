import Refinement.TypeScript.Query
import Refinement.TypeScript.Submission

namespace OpenASL.Engine
open TypeScript

def declarations :=
  typescriptBindings% "packages/engine/src/core/registry.ts" ["ANY_DECISION"] ++
  typescriptBindings% "packages/engine/src/core/engine.ts" ["answers"] ++
  typescriptBindings% "packages/rules/src/common/turn.ts" ["PHASE_DECISION"]

def decision := typescript% "packages/engine/src/core/engine.ts" "method:Engine:currentDecision"
def check := typescript% "packages/engine/src/core/engine.ts" "method:Engine:validate"

structure Request where
  id : String
  kind : String := "phase"
  owner : String := "ru"
  side : String := "ru"
  reply : Option String := none

def Request.current (r : Request) := Value.object
  [("id",.str r.id),("kind",.str r.kind),("owner",.str r.owner)]

def Request.send (r : Request) (fields : Scope) : Scope :=
  (("decisionId",.str (r.reply.getD r.id)) :: ("side",.str r.side) :: fields)

private def bridge (outside : Host) (env binding : Value) : Host
  | "env", [_] => some env
  | "actions.get", [.str key] => do
    let .str action ← binding.get (.str "type") | none
    guard (action == key)
    return binding
  | name, args => outside name args

structure Invocation where
  validator : Submission.Method
  state : Scope
  action : Scope

def Invocation.validate (i : Invocation) := i.validator i.state i.action

def Invocation.submit (i : Invocation) (step : Submission.Method) (auto : Submission.Automatic) :=
  Submission.run i.validator step auto i.state i.action

theorem Invocation.denied {i : Invocation} {message : String}
    (error : i.validate = some (.str message)) (nonempty : message.isEmpty = false)
    (step : Submission.Method) (auto : Submission.Automatic) :
    i.submit step auto = some (.error (Submission.ruleError message)) :=
  Submission.refused step auto error nonempty

theorem Invocation.accepted {i : Invocation} (ok : i.validate = some .null)
    (step : Submission.Method) (auto : Submission.Automatic) :
    i.submit step auto = ((step i.state i.action).bind (auto · "auto")).map Except.ok :=
  Submission.approved step auto ok

def submit (i : Option Invocation) (step : Submission.Method) (auto : Submission.Automatic) :=
  i.bind (fun call => call.submit step auto)

theorem rejected {i : Option Invocation} {message : String}
    (error : i.bind Invocation.validate = some (.str message)) (nonempty : message.isEmpty = false)
    (step : Submission.Method) (auto : Submission.Automatic) :
    submit i step auto = some (.error (Submission.ruleError message)) := by
  cases i with
  | none => contradiction
  | some i => exact Invocation.denied (i := i) error nonempty step auto

theorem proceeds {i : Option Invocation} (ok : i.bind Invocation.validate = some .null) :
    ∃ call, i = some call ∧ ∀ step auto, submit i step auto =
      ((step call.state call.action).bind (auto · "auto")).map Except.ok := by
  cases i with
  | none => contradiction
  | some i => exact ⟨i,rfl,Invocation.accepted (i := i) ok⟩

private def method (outside : Host) (scope attrs : Scope) (hooks : List Tree)
    (empty : List String) (contract : Tree) : Submission.Method := fun prior command => do
  let state := Value.object prior
  let env := Value.object (("state",state) :: attrs)
  let vm := machine closed 64
  let globals ← vm.bindings [] declarations
  let binding ← vm.eval (globals ++ scope) contract
  let host := bridge outside env binding
  let queries := Query.dispatch host scope env (Query.sorted (← hooks.mapM Query.hook)) empty 10
  let engine := Value.object [
    ("currentDecision",← vm.eval globals decision),("env",.external "env"),
    ("ruleset",.object [("actions",.object [("get",.external "actions.get")])])]
  (machine queries 80).run (("this",engine) :: globals) check [state,.object command]

/-- Supply a single live decision, one registration for the requested
    type and the query environment for that observed state. -/
def invocation (outside : Host) (scope : Scope) (snapshot : Value) (hooks : List Tree)
    (empty : List String) (contract : Tree) (r : Request) (fields : Scope) :
    Option Invocation := do
  let .object attrs := snapshot | none
  let .object prior ← snapshot.get (.str "state") | none
  let state := ("decisions",Value.array [r.current]) :: prior
  return ⟨method outside scope attrs hooks empty contract,state,r.send fields⟩

def validate (outside : Host) (scope : Scope) (snapshot : Value) (hooks : List Tree)
    (empty : List String) (contract : Tree) (r : Request) (fields : Scope) :
    Option Value :=
  (invocation outside scope snapshot hooks empty contract r fields).bind Invocation.validate

def message : Option Value → Option String
  | some (.str text) => some text
  | _ => none

theorem message_iff (v : Option Value) (s : String) :
    message v = some s ↔ v = some (.str s) := by
  cases v with
  | none => simp [message]
  | some v => cases v <;> simp [message]

end OpenASL.Engine
