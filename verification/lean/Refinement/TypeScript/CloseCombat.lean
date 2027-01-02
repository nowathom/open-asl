import Refinement.TypeScript.Selectors

namespace OpenASL.Tables.Close
open TypeScript Play Play.CloseCombat

def label (row : OddsRow) : String :=
  if row.defender == 5 then "<1:4"
  else toString row.attacker ++ ":" ++ toString row.defender

/-- The extra 1/10⁹ in the source comparison cannot cross a
    threshold x/y when the gap is at least 1/(defense*y). -/
theorem epsilon_preserves (attack defense x y : Nat) (gap : defense * y < 1000000000) :
    x * (defense * 1000000000) ≤ (attack * 1000000000 + defense) * y ↔
      x * defense ≤ attack * y := by
  rw [← Nat.mul_assoc,Nat.add_mul,Nat.mul_right_comm attack 1000000000]
  omega

def expected (a b : Nat) : String :=
  ((fourthEdition.column a b).map label).getD "<1:4"

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

-- The denominator of a Value.ratio is stored as its predecessor.
-- The loop starts after the guard, the division and the null initializer.
private def captured := ((machine closed 54).bindings [] selectors).getD []

private def initial (a d : Nat) (best : Value) : Frame :=
  {scope := [("best",best),("r",.ratio a d),("defense",.num (d+1 : Nat)),
      ("attack",.num a),("env",lookupEnv.getD .undefined)] ++ captured}

-- Read the loop and the comparison from the parsed function. A change in
-- its structure must also satisfy the shape and call lemmas below.
private def body : Tree :=
  match selectors.lookup "ccOdds" with
  | some (.node .lambda _ [_,.node .block _ [_,_,_,.node .forOf _ [_,_,t],_]]) => t
  | _ => .node .absent "" []

private def iteration (f : Frame) (v : Value) : Option Frame := do
  if f.returned.isSome then return f
  let out ← (machine closed 51).exec (("c",v) :: f.scope) body
  return {out with scope := out.scope.drop 1, skip := false}

private def columns : List Value := ["<1:4","1:4","1:2","1:1","3:2","2:1","3:1","4:1","6:1","8:1"].map .str

private def expression : Tree :=
  match selectors.lookup "ccOdds" with
  | some (.node .lambda _ [_,.node .block _ [_,_,_,.node .forOf _ [_,xs,_],_]]) => xs
  | _ => .node .absent "" []

private theorem array_eval (a d : Nat) :
    (machine closed 51).eval (initial a d .null).scope expression =
      some (.array columns) := by rfl

private theorem executeLoop (env : Scope) (xs : Tree) (cs : List Value)
    (values : (machine closed 51).eval env xs = some (.array cs)) :
    (machine closed 52).exec env (.node .forOf "" [.node .ref "c" [],xs,body]) =
      cs.foldlM iteration {scope := env} := by
  change TypeScript.statement (machine closed 51).eval (machine closed 51).exec 51 env
    (.node .forOf "" [.node .ref "c" [],xs,body]) = _
  rw [TypeScript.statement]
  rw [values]
  rfl

private theorem unfoldLoop (a d : Nat) :
    (machine closed 52).exec (initial a d .null).scope
      (.node .forOf "" [.node .ref "c" [],expression,body]) =
      columns.foldlM iteration (initial a d .null) :=
  executeLoop _ _ _ (array_eval a d)

private def source : List Tree :=
  match selectors.lookup "ccOdds" with
  | some (.node .lambda _ [_,.node .block _ code]) => code
  | _ => []

private def input (a d : Nat) : Scope :=
  [("defense",.num (d+1 : Nat)),("attack",.num a),("env",lookupEnv.getD .undefined)] ++ captured

-- At depth 54, invocation runs the function block at 53, each statement
-- at 52 and the loop body at 51.
private def action (f : Frame) (statement : Tree) : Option Frame :=
  if f.returned.isSome || f.skip then some f else (machine closed 52).exec f.scope statement

private theorem return_block (env : Scope) (code : List Tree) :
    ((machine closed 53).exec env (.node .block "" code)).map Frame.returned =
    (code.foldlM action {scope := env}).map Frame.returned := by
  change (TypeScript.statement (machine closed 52).eval (machine closed 52).exec 52 env
    (.node .block "" code)).map Frame.returned = _
  rw [TypeScript.statement]
  change ((code.foldlM action {scope := env}).map
    (fun f => {f with scope := f.scope.drop (f.scope.length - env.length)})).map Frame.returned = _
  rw [Option.map_map]
  rfl

private theorem execute_code (self : Option String) (ps : List Tree) (code : List Tree)
    (env scope : Scope) (args : List Value) (result : Value)
    (input : arguments (machine closed 53).eval
      (match self with
       | some n => (n,.closure self ps (.node .block "" code) env) :: env
       | none => env) ps args = some scope)
    (finished : (code.foldlM action {scope := scope}).map Frame.returned = some (some (.ok result))) :
    (machine closed 54).apply (.closure self ps (.node .block "" code) env) args = some result := by
  rw [← return_block] at finished
  change invoke closed (machine closed 53).eval (machine closed 53).exec
    (.closure self ps (.node .block "" code) env) args = _
  cases h : (machine closed 53).exec scope (.node .block "" code) with
  | none => simp [h] at finished
  | some frame =>
    simp [h] at finished
    cases self <;> simp_all only [invoke,call,Option.bind_eq_bind,Option.some_bind,Option.getD_some,Option.pure_def]

private def parameters : List Tree :=
  match selectors.lookup "ccOdds" with
  | some (.node .lambda _ [.node .params _ ps,_]) => ps
  | _ => []

private theorem selected (name : String) (args : List Value) (scope : Scope) (fn env v : Value)
    (found : (machine closed 54).bindings [] selectors = some scope)
    (look : scope.lookup name = some fn) (table : lookupEnv = some env)
    (called : (machine closed 54).apply fn (env :: args) = some v) :
    select name args = some v := by
  simp only [select,found,Option.bind_eq_bind,Option.some_bind,look,table,called]

private def fn := Value.closure (some "ccOdds") parameters (.node .block "" source) captured.tail
private def table := lookupEnv.getD .undefined
private def args (a d : Nat) := [Value.num a,.num (d+1 : Nat)]

private theorem found : (machine closed 54).bindings [] selectors = some captured := rfl
private theorem name : captured.lookup "ccOdds" = some fn := rfl
private theorem env : lookupEnv = some table := rfl
private theorem bound (a d : Nat) :
    arguments (machine closed 53).eval (("ccOdds",fn) :: captured.tail) parameters
      (table :: args a d) = some (input a d) := by rfl

private theorem enters (a d : Nat) (v : Value)
    (finished : (source.foldlM action {scope := input a d}).map Frame.returned = some (some (.ok v))) :
    odds a (d+1) = some v :=
  selected "ccOdds" (args a d) captured fn table v found name env
    (execute_code _ _ _ _ _ _ _ (bound a d) finished)

private def mainLoop := Tree.node .forOf "" [.node .ref "c" [],expression,body]

private def returnBest := Tree.node .ret "" [.node .ref "best" []]

private theorem stitched (code front : List Tree) (middle last : Tree)
    (s x y z : Frame)
    (shape : code = front ++ [middle,last])
    (pre : front.foldlM action s = some x)
    (step : action x middle = some y)
    (post : action y last = some z) :
    (code.foldlM action s).map Frame.returned = some z.returned := by
  rw [shape,List.foldlM_append,pre]
  change ([middle,last].foldlM action x).map Frame.returned = _
  rw [List.foldlM_cons,step]
  change ([last].foldlM action y).map Frame.returned = _
  rw [List.foldlM_cons,post]
  rfl

private theorem shape : source = source.take 3 ++ [mainLoop,returnBest] := rfl
private theorem pre (a d : Nat) :
    (source.take 3).foldlM action {scope := input a d} = some (initial a d .null) := by rfl
private theorem post (a d : Nat) (v : Value) :
    action (initial a d v) returnBest =
      some {initial a d v with returned := some (.ok v)} := by rfl

private theorem finish (a d : Nat) (v : Value)
    (computed : columns.foldlM iteration (initial a d .null) = some (initial a d v)) :
    odds a (d+1) = some v := by
  have result : action (initial a d .null) mainLoop = some (initial a d v) :=
    (unfoldLoop a d).trans computed
  exact enters a d v (stitched _ _ _ _ _ _ _ _ shape (pre a d) result (post a d v))

private def test : Tree := match body with
  | .node .branch _ [t,_,_] => t
  | _ => .node .absent "" []

private def compared (a d : Nat) (v : Value) (s : String) : Option Value :=
  (machine closed 50).eval (("c",.str s) :: (initial a d v).scope) test

private def limit (a d x y : Nat) :=
  decide (x * ((d+1)*1000000000-1+1) ≤ (a*1000000000 + 1*(d+1))*y)

private theorem test0 (a d : Nat) (v : Value) :
    compared a d v "<1:4" =
      some (.bool (decide ((0 : Nat) * ((d+1)*1000000000-1+1) ≤ a*1000000000 + 1*(d+1)))) := by rfl

private theorem transition (a d : Nat) (v : Value) (s : String) (p : Bool)
    (test : compared a d v s = some (.bool p)) :
    iteration (initial a d v) (.str s) =
      some (initial a d (if p then .str s else v)) := by
  ts_rw test
  cases p <;> rfl

-- The first label is the fallback for all odds below 1:4. It has a
-- numeric threshold of zero in TypeScript. The other nine are ratios.
private def rowsDesc := fourthEdition.descending.take 9

private theorem tested (a d : Nat) (v : Value) (r : OddsRow) (mem : r ∈ rowsDesc) :
    compared a d v (label r) = some (.bool (limit a d r.attacker r.defender)) := by
  simp only [rowsDesc,fourthEdition,List.take_succ_cons,List.take_zero,List.mem_cons] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> first | contradiction | rfl

private theorem step (a d : Nat) (v : Value) (r : OddsRow) (mem : r ∈ rowsDesc)
    (bound : d+1 < 250000000) :
    iteration (initial a d v) (.str (label r)) =
      some (initial a d (if r.affordable a (d+1) then .str (label r) else v)) := by
  have max : ∀ t ∈ rowsDesc, t.defender ≤ 4 := by decide +kernel
  have gap : (d+1)*r.defender < 1000000000 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (d+1) (max _ mem)) (by omega)
  have same : limit a d r.attacker r.defender = r.affordable a (d+1) := by
    unfold limit OddsRow.affordable
    rw [Nat.sub_add_cancel (by omega),Nat.one_mul,decide_eq_decide,
      epsilon_preserves a (d+1) r.attacker r.defender gap,Nat.mul_comm a]
  exact transition a d v _ _ (by rw [tested a d v r mem,same])

private theorem first (a d : Nat) :
    iteration (initial a d .null) (.str "<1:4") = some (initial a d (.str "<1:4")) := by
  apply transition a d .null "<1:4" true
  simp [test0]

private def readColumn (a d : Nat) (rs : List OddsRow) : String :=
  ((rs.find? fun r => r.affordable a (d+1)).map label).getD "<1:4"

private theorem scan (a d : Nat) (bound : d+1 < 250000000) (rs : List OddsRow)
    (part : rs ⊆ rowsDesc) :
    (rs.reverse.map (fun r => Value.str (label r))).foldlM iteration
      (initial a d (.str "<1:4")) = some (initial a d (.str (readColumn a d rs))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.reverse_cons,List.map_append,List.foldlM_append,ih (fun _ mem => part (List.mem_cons_of_mem _ mem))]
    simp only [List.map_cons,List.map_nil,List.foldlM_cons,List.foldlM_nil,pure_bind,bind_pure]
    change iteration (initial a d (.str (readColumn a d rs))) (.str (label r)) = _
    rw [step a d _ _ (part List.mem_cons_self) bound]
    cases h : r.affordable a (d+1) <;> simp [readColumn,List.find?_cons,h]

private theorem column (a d : Nat) : readColumn a d rowsDesc = expected a (d+1) := by
  have split : fourthEdition.descending = rowsDesc ++ [⟨1,5,2⟩] := rfl
  unfold readColumn expected OddsTable.column
  rw [split,List.find?_append]
  cases rowsDesc.find? (fun r => r.affordable a (d+1)) with
  | none => cases h : OddsRow.affordable ⟨1,5,2⟩ a (d+1) <;> simp [h] <;> rfl
  | some _ => rfl

private theorem prepend {a : Value} {l : List Value} {s t u : Frame}
    (init : iteration s a = some t) (after : l.foldlM iteration t = some u) :
    (a :: l).foldlM iteration s = some u := by
  rw [List.foldlM_cons,init]
  exact after

private theorem sweep (a d : Nat) (bound : d+1 < 250000000) :
    columns.foldlM iteration (initial a d .null) = some (initial a d (.str (expected a (d+1)))) := by
  have cols : columns = .str "<1:4" :: rowsDesc.reverse.map (fun r => Value.str (label r)) := rfl
  rw [cols,← column]
  exact prepend (first a d) (scan a d bound rowsDesc (by exact fun _ h => h))

/-- Agreement covers all attacks and positive defense under this bound in
    the exact arithmetic model. The guard keeps the tolerance smaller
    than any gap between a ratio and one of the nine cutoffs. -/
theorem choose_exact (a : Nat) {d : Nat} (defense : 0 < d) (bound : d < 250000000) :
    odds a d = some (.str (expected a d)) := by
  cases d with
  | zero => contradiction
  | succ n => exact finish a n _ (sweep a n bound)

def killNumber (attack defense : Nat) : Option Int := do
  let .str heading ← odds attack defense | none
  asNumber (ccKill heading)

theorem labels (row : OddsRow) (mem : row ∈ fourthEdition.descending) :
    asNumber (ccKill (label row)) = some (row.killNumber : Int) := by
  have every : ∀ r ∈ fourthEdition.descending,
      asNumber (ccKill (label r)) = some (r.killNumber : Int) := by decide +kernel
  exact every row mem

theorem threshold (a : Nat) {d : Nat} (defense : 0 < d) (bound : d < 250000000) :
    killNumber a d = some ((((fourthEdition.column a d).map OddsRow.killNumber).getD
      fourthEdition.belowFirstThreshold : Nat) : Int) := by
  unfold killNumber
  rw [choose_exact a defense bound]
  change asNumber (ccKill (expected a d)) = _
  unfold expected
  cases h : fourthEdition.column a d with
  | none => decide +kernel
  | some r => exact labels r (List.mem_of_find?_eq_some h)

def reaches (attack defense : Nat) (modified : Int) : Prop :=
  ∃ k, killNumber attack defense = some k ∧ modified ≤ k

theorem kill_iff {a d : Nat} (attack : 0 < a) (defense : 0 < d)
    (bound : d < 250000000) (modified : Int) :
    reaches a d modified ↔ fourthEdition.kill a d modified = true := by
  simp [reaches,threshold a defense bound,OddsTable.kill,attack,defense]

end OpenASL.Tables.Close
