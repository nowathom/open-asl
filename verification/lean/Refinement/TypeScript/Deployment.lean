import Scenarios.SL1Standard
import Refinement.TypeScript.Destroy

namespace OpenASL.Deployment
open Play SL1

/-- Each pair gives an axial site and the number of placements at that
    site in card order. The runtime decoder checks all 53 placements. -/
def groups : List (Hex × Nat) :=
  [(⟨5,3⟩,6),(⟨10,0⟩,6),(⟨8,3⟩,7),(⟨12,1⟩,6),(⟨12,3⟩,3),
   (⟨13,-2⟩,4),(⟨13,-3⟩,1),(⟨9,-2⟩,3),(⟨12,-4⟩,3),(⟨13,-4⟩,1),
   (⟨5,1⟩,4),(⟨6,0⟩,3),(⟨6,1⟩,3),(⟨4,2⟩,3)]

def placements : Setup.Log Turn.PlayerTurn :=
  (groups.flatMap fun (h,n) => List.replicate n h).zipIdx.map fun (h,id) =>
    .place (if id < 28 then .second else .first) ⟨id⟩ h

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option Elab.async false

theorem deployed : checkSetupComplete [1] (Card.setup .squadLeaderFourth) placements = true := by
  decide +kernel

theorem stacked :
    Stacking.check (Card.roster .squadLeaderFourth) (Setup.position placements) = true := by
  decide +kernel

theorem sites : ∀ p ∈ placements, p.destination ∈ Card.grid.entries.map Prod.snd := by
  decide +kernel

theorem quietOf (placements : Setup.Log Turn.PlayerTurn)
    (deployed : checkSetupComplete [1] (Card.setup .squadLeaderFourth) placements = true)
    (stacked : Stacking.check (Card.roster .squadLeaderFourth) (Setup.position placements) = true)
    (sites : ∀ p ∈ placements, p.destination ∈ Card.grid.entries.map Prod.snd)
    (board : Boards.Board01.SightBoard) (matched : Card.boardMatches board = true) :
    ∃ before, Destroy.Opening board placements [] before := by
  obtain ⟨legal,all⟩ := (checkSetupComplete_iff ..).mp deployed
  refine ⟨_,legal,all,(Stacking.check_iff ..).mp stacked,?_,
    _,⟨Or.inl rfl,?_,rfl,.nil _⟩,rfl,rfl⟩
  · intro p present
    obtain ⟨⟨a,h⟩,member,eq⟩ := List.mem_map.mp (sites p present)
    change h = p.destination at eq
    have ok := (Card.boardMatches_iff board).mp matched
    have marked := (ok.1 a h ((Board.AddressTable.resolve_iff ..).mpr member)).2
    obtain ⟨_,_,_,ink⟩ := (Card.marked_iff ..).mp marked
    change (if Card.playable p.destination then board.marks p.destination else none).isSome = true
    have onMap : Card.playable h = true := Card.all_sites_playable (a,h) member
    simp [← eq,onMap,ink]
  · exact ⟨trivial,.nil _⟩

theorem quiet (board : Boards.Board01.SightBoard) (matched : Card.boardMatches board = true) :
    ∃ before, Destroy.Opening board placements [] before :=
  quietOf placements deployed stacked sites board matched

def atG6 : Setup.Log Turn.PlayerTurn :=
  placements.map fun p =>
    if p.counterId == ⟨3⟩ then .place .second ⟨3⟩ ⟨6,3⟩ else p

theorem g6 (board : Boards.Board01.SightBoard) (matched : Card.boardMatches board = true) :
    ∃ before, Destroy.Opening board atG6 [] before :=
  quietOf atG6 (by decide +kernel) (by decide +kernel) (by decide +kernel) board matched

theorem missing (board : Boards.Board01.SightBoard) (matched : Card.boardMatches board = true)
    {accepts : List RallyPhase.Event → Prop}
    (encoding : accepts [Destroy.order] → ∃ step auto result,
      Engine.submit (Destroy.command "RPh") step auto = some (.ok result)) :
    ¬Refinement.Complete accepts (fun rs => ∃ out, Destroy.Opening board placements rs out) := by
  obtain ⟨_,initial⟩ := quiet board matched
  exact Destroy.incomplete initial encoding

open Boards.Board01 in
theorem standard_missing :
    (∃ after, Destroy.Opening standard placements [Destroy.order] after ∧
      after.weapon ⟨35⟩ = some .eliminated) ∧
    ∀ step auto, Engine.submit (Destroy.command "RPh") step auto =
      some (.error (Submission.ruleError Destroy.refusal)) := by
  obtain ⟨_,opening⟩ := quiet standard Card.standard_matches
  obtain ⟨after,legal,gone,_⟩ := Destroy.permitted _ _ opening
  exact ⟨⟨after,legal,gone⟩,Destroy.throws⟩

end OpenASL.Deployment
