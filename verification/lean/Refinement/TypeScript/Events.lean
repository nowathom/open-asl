import Refinement.TypeScript.Source

namespace OpenASL.Events
open TypeScript

def source := typescript% "packages/engine/src/core/engine.ts" "method:Engine:applyEvents"

abbrev Reducer := Value → Value → Option Value

private def engine := Value.object [("applyOne", .external "applyOne")]

private def host (one : Reducer) : Host
  | "applyOne", [s,e] => one s e
  | _, _ => none

def replay (one : Reducer) (start : Scope) (xs : List Value) : Option Value :=
  (machine (host one) 32).run [("this",engine)] source [.object start,.array xs]

/-- Loop invariant for the local accumulator. The equality in
    `fold_exact` checks this body against the extracted method. -/
private def body : Tree :=
  .node .exec "" [.node .binary "=" [.node .ref "s" [],.node .call ""
    [.node .get "" [.node .ref "this" [],.node .str "applyOne" []],
      .node .ref "s" [],.node .ref "ev" []]]]

private def advance (one : Reducer) (f : Frame) (v : Value) : Option Frame := do
  if f.returned.isSome then return f
  let out ← (machine (host one) 29).exec (("ev",v) :: f.scope) body
  return {out with scope := out.scope.drop 1, skip := false}

private def frame (start : Scope) (all : List Value) (s : Value) : Frame :=
  {scope := [("s",s),("events",.array all),("state",.object start),("this",engine)]}

set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem iterate (one : Reducer) (start : Scope) (all : List Value)
    (xs : List Value) (s : Value) :
    xs.foldlM (advance one) (frame start all s) =
      (xs.foldlM one s).map (frame start all) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    have step : advance one (frame start all s) e = (one s e).map (frame start all) := by
      cases h : one s e <;> ts_rw h <;> rfl
    rw [step]
    cases one s e with
    | none => rfl
    | some next => exact ih next

/-- The order holds for every finite log, including a failure to apply
    an event. The individual event reducers are parameters. -/
theorem fold_exact (one : Reducer) (start : Scope) (xs : List Value) :
    replay one start xs = xs.foldlM one (.object start) := by
  ts_rw (iterate one start xs xs (.object start))
  cases xs.foldlM one (.object start) <;> rfl

theorem replay_append {one : Reducer} {start middle : Scope} {first : List Value}
    (after : replay one start first = some (.object middle)) (later : List Value) :
    replay one start (first ++ later) = replay one middle later := by
  rw [fold_exact] at after
  rw [fold_exact, List.foldlM_append, after, fold_exact]
  rfl

/-- Per-submission comparisons suffice for replaying the concatenated
    journal of the same play from its initial snapshot. -/
inductive Checked (one : Reducer) : Scope → List (List Value) → Scope → Prop where
  | start (state) : Checked one state [] state
  | submit {initial state next journal events} :
      Checked one initial journal state →
      replay one state events = some (.object next) →
      Checked one initial (journal ++ [events]) next

theorem journal_exact {one : Reducer} {initial final : Scope} {journal : List (List Value)}
    (ok : Checked one initial journal final) :
    replay one initial journal.flatten = some (.object final) := by
  induction ok with
  | start => rw [fold_exact]; rfl
  | submit _ step ih =>
    rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, replay_append ih]
    exact step

end OpenASL.Events
