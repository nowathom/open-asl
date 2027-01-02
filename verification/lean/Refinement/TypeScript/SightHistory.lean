import Refinement.TypeScript.SightLine
import Refinement.TypeScript.Links

namespace OpenASL.SightLine
open Play Boards.Board01 SL1 InfantryFire

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option Elab.async false

inductive Method where
  | together | directed | gun
  deriving Repr, DecidableEq

def Method.plan (m : Method) : Plan := {
  target := finish
  sources := (if m == .gun then [] else [.inherent ⟨34⟩]) ++ [.support ⟨34⟩ ⟨35⟩]
  direction := {directors := if m == .directed then [⟨33⟩] else []}
  originFloor := fun _ => .ground
  targetFloor := .ground }

theorem may_declare {b : SightBoard} {s : Links.Start}
    (initial : Destroy.Opening b Deployment.atG6 [] s) (m : Method) :
    Links.Legal s m.plan := by
  rw [← Links.allows_iff]
  obtain ⟨_,_,_,_,_,⟨_,_,_,rally⟩,_,rfl⟩ := initial
  cases rally
  cases m <;> rfl

theorem resolved {b : SightBoard} (read : evidence b = true) {s : Links.Start}
    (initial : Destroy.Opening b Deployment.atG6 [] s) (m : Method)
    {roll : Dice.Pair} {out : InfantryMorale.Record Nat}
    (accepted : InfantryMorale.LegalPrep {} s.fire s.counters (fun _ => m.plan) s.past
      [.fire (.declare .first 1),.fire (.resolve ⟨1,roll⟩)] out) :
    ∃ r, out.fire.reports = [(1,r)] ∧ r.effect = .blocked := by
  have board : s.fire.board = fireBoard b Card.playable := by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := initial
    rfl
  have origin : s.fire.movement.position ⟨34⟩ = some start := by
    obtain ⟨_,_,_,_,_,⟨_,_,_,rally⟩,_,rfl⟩ := initial
    cases rally
    rfl
  have first : s.fire.previousRulings = [] := by
    obtain ⟨_,_,_,_,_,⟨_,_,_,rally⟩,_,rfl⟩ := initial
    cases rally
    rfl
  cases accepted.2 with
  | cons decl rest =>
  cases rest with
  | cons step last =>
  cases last
  obtain ⟨_,_,_,⟨_,_,_,_,rfl⟩,rfl⟩ := decl
  obtain ⟨hit,done,rfl⟩ := step
  refine ⟨hit.main.common,rfl,primary_blocked read board rfl ?_ rfl ?_ done.2.2.1⟩
  · intro src mem
    have same : src.operator = ⟨34⟩ := by
      cases m <;> simp [FireAttack.live,Method.plan] at mem
      · rcases mem with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
      · rcases mem with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
      · obtain ⟨_,_,rfl⟩ := mem
        rfl
    rw [same]
    exact origin
  · change SightRulings.lookup _ s.fire.previousRulings = none
    rw [first]
    rfl

end OpenASL.SightLine
