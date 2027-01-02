import Scenarios.SL1Standard
import Refinement.TypeScript.FireDecision
import Refinement.TypeScript.Links

namespace OpenASL.Links
open Play SL1 TypeScript

def g3 := "ru.9.0.ru.628.4"
def e4 := "ru.9.0.ru.628.10"
def leader := "ru.9.1.ru.L102.1"

def env := Fire.environmentWith [
  (g3,Fire.piece g3 "ru.628" "hex" "hex" "1G3"),
  (e4,Fire.piece e4 "ru.628" "hex" "hex" "1E4"),
  (leader,Fire.piece leader "ru.L102" "hex" "hex" "1F3")]

private def around (neighbors : List String) : Option Value :=
  some (.array (neighbors.map .str))

def reads : Host
  | "neighbors", [.str "1G3"] => around ["1G2","1H2","1H3","1G4","1F3","1F2"]
  | "neighbors", [.str "1E4"] => around ["1E3","1F3","1F4","1E5","1D4","1D3"]
  | "distance", [.str "1G3",.str "1F5"] => some (.num 3)
  | "distance", [.str "1E4",.str "1F5"] => some (.num 2)
  | name,args => Fire.reads .repeatedSquad name args

def submission (reverse : Bool) : Option Engine.Invocation := do
  let units := if reverse then [e4,g3] else [g3,e4]
  let decl := Value.object [
    ("units",.array (units.map .str)),("sw",.array []),("target",.str "1F5")]
  Engine.invocation reads (← Fire.scope) env Fire.legality Fire.empty Fire.command {id := "d125"}
    [("type",.str "fire"),("decl",decl)]

def validate (reverse : Bool) := (submission reverse).bind Engine.Invocation.validate

def refusal := "Fire Group units must be in contiguous hexes"

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option Elab.async false

theorem refused (reverse : Bool) : validate reverse = some (.str refusal) := by
  rw [← Engine.message_iff]
  cases reverse <;> decide +kernel

theorem throws (reverse : Bool) (step : Submission.Method) (auto : Submission.Automatic) :
    Engine.submit (submission reverse) step auto = some (.error (Submission.ruleError refusal)) :=
  Engine.rejected (i := submission reverse) (refused reverse) (by decide) step auto

/-- Neither order of these two firers has a normal return in the observed
    phase. Adding a firing counter, weapon or direction changes the attack. -/
theorem incomplete (board : Boards.Board01.SightBoard) (matched : Card.boardMatches board = true)
    {accepts : InfantryFire.Plan → Prop}
    (encoding : accepts plan → ∃ reverse step auto result,
      Engine.submit (submission reverse) step auto = some (.ok result)) :
    ¬Refinement.Complete accepts (fun p =>
      ∃ s, Destroy.Opening board Deployment.placements [] s ∧ Legal s p) := by
  obtain ⟨s,start⟩ := Deployment.quiet board matched
  intro complete
  obtain ⟨rev,step,auto,_,normal⟩ :=
    encoding (complete _ ⟨s,start,(with_leader start).1⟩)
  rw [throws rev step auto] at normal
  cases normal

open Boards.Board01 in
theorem standard_missing :
    (∃ s, Destroy.Opening standard Deployment.placements [] s ∧ Legal s plan) ∧
    ∀ reverse step auto, Engine.submit (submission reverse) step auto =
      some (.error (Submission.ruleError refusal)) := by
  obtain ⟨s,start⟩ := Deployment.quiet standard Card.standard_matches
  exact ⟨⟨s,start,(with_leader start).1⟩,throws⟩

end OpenASL.Links
