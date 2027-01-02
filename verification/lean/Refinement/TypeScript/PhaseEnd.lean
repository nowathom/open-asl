import Refinement.TypeScript.Engine
import Refinement.TypeScript.Movement

namespace OpenASL.PhaseEnd
open TypeScript Play

def functions :=
  typescriptBindings% "packages/rules/src/sl/berserk.ts" ["SL_BERSERK"] ++
  typescriptBindings% "packages/rules/src/common/pieces.ts" ["byId"]

def callbacks :=
  typescriptHooks% "packages/rules/src/sk1/rout.ts" ["sk1.rout.end-blocked"] ++
  typescriptHooks% "packages/rules/src/sl/berserk.ts" ["sl.berserk.mustCharge"]

def check := typescript% "packages/rules/src/common/turn.ts" "action:endPhase:contract"

/-- Object.values enumerates 28 German and 25 Russian counters in this
    snapshot. Keys are immaterial. The filter only reads side and the
    berserk tag before rejecting each item. -/
def pieces : Value :=
  let sides := List.replicate 28 "ge" ++ List.replicate 25 "ru"
  .object (sides.zipIdx.map fun (side,n) =>
    ("p" ++ toString n,.object [("side",.str side),("tags",.object [])]))

def env := Value.object [
  ("state",.object [("pieces",pieces),("attacker",.str "ru"),("phase",.str "MPh")]),
  ("query",.external "query")]

def host : Host
  | "values", [.object fields] => some (.array (fields.map Prod.snd))
  | _, _ => none

def validate : Option Value := do
  let scope ← (machine closed 32).bindings [("Object",.object [("values",.external "values")])] functions
  Engine.validate host scope env callbacks [] check {id := "d138"} [("type",.str "endPhase")]

private def returnsNull : Option Value → Bool
  | some .null => true
  | _ => false

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem approved : validate = some .null := by
  have yes : returnsNull validate = true := by decide +kernel
  cases h : validate with
  | none => simp [h,returnsNull] at yes
  | some v => cases v <;> simp [h,returnsNull] at yes
              rfl

theorem limit {roster : Roster (Stacking.Profile Turn.PlayerTurn)} {pos : Stacking.Position}
    (legal : Stacking.Legal roster pos) (side : Turn.PlayerTurn) (site : Hex) :
    (Stacking.occupants roster.counters pos side site).count .squad ≤ 3 := by
  by_cases member : Stacking.Kind.squad ∈ Stacking.occupants roster.counters pos side site
  · obtain ⟨c,mem,here⟩ := List.mem_filterMap.mp member
    split at here
    · rename_i h
      rw [← h.1]
      exact (legal c mem site h.2).2.1
    · contradiction
  · simp [List.count_eq_zero_of_not_mem member]

/-- Every checked basic Movement ending projects to a legal count.
    This includes explicit releases as well as an implicit final stop. -/
def Ending (count : Nat) : Prop :=
  ∃ (α : Type) (dec : DecidableEq α) (options : MatchOptions)
      (d : Movement.Definition Turn.PlayerTurn) (past : History (TurnHistory.Event α))
      (phase : History (TurnHistory.Event α Movement.Step)) (steps : History Movement.Event),
    letI := dec
    let s := Movement.replay d steps
    options.checkMovementPhase d past phase = true ∧ movementSteps phase = some (steps ++ [.finish]) ∧
    count = (Stacking.occupants (s.controlled d).counters s.position .first ⟨5,1⟩).count .squad

theorem bound {n} (closed : Ending n) : n ≤ 3 := by
  obtain ⟨α,dec,options,d,past,phase,steps,valid,mapped,rfl⟩ := closed
  obtain ⟨_,_,_,_,same,ok⟩ := (checkMovementPhase_iff ..).mp valid
  rw [mapped] at same
  cases same
  have finish := (Movement.finish_iff ..).mp ((Movement.check_iff_valid ..).mpr ok)
  exact limit finish.2.2.2.2 _ _

/-- At the observed G3→F3 decision even a direct endPhase passes.
    The runtime check independently measures the four squads at F3. -/
theorem four_squads : validate = some .null ∧ ¬Ending 4 :=
  ⟨approved,fun h => (by decide : ¬4 ≤ 3) (bound h)⟩

theorem unsound_if_observed {accepted : Nat → Prop} (observed : accepted 4) :
    ¬Refinement.Sound accepted Ending :=
  fun sound => four_squads.2 (sound _ observed)

end OpenASL.PhaseEnd
