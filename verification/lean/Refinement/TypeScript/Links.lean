import Refinement.TypeScript.Deployment

namespace OpenASL.Links
open Play SL1

def attack : FireDeclaration.Attack :=
  ⟨⟨5,3⟩,[.inherent ⟨44⟩,.inherent ⟨50⟩]⟩

def plan : InfantryFire.Plan := {
  toAttack := attack
  links := [⟨40⟩]
  originFloor := fun _ => .ground
  targetFloor := .ground }

abbrev Start := AfterRally Boards.Board01.Footprint Nat

def Legal (s : Start) (p : InfantryFire.Plan) :=
  ∃ out, InfantryMorale.LegalPrep {} s.fire s.counters (fun _ => p) s.past
    [.fire (.declare .first 1)] out

def allows (s : Start) (p : InfantryFire.Plan) : Bool :=
  (InfantryMorale.prep {} s.fire s.counters (fun _ => p) s.past [.fire (.declare .first 1)]).isSome

theorem allows_iff (s : Start) (p : InfantryFire.Plan) : allows s p = true ↔ Legal s p := by
  simp [allows,Legal,Option.isSome_iff_exists,InfantryMorale.prep_iff]

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem with_leader {board : Boards.Board01.SightBoard} {s : Start}
    (initial : Destroy.Opening board Deployment.placements [] s) :
    Legal s plan ∧ ¬Legal s {plan with links := []} := by
  rw [← allows_iff,← allows_iff]
  obtain ⟨_,_,_,_,_,⟨_,_,_,rally⟩,_,rfl⟩ := initial
  cases rally
  exact ⟨rfl,Bool.false_ne_true⟩

end OpenASL.Links
