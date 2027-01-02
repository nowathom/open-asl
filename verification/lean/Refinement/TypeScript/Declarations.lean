import Agreement
import Scenarios.SL1Declarations

namespace OpenASL.Fire
open Play SL1 FireDeclaration

variable [DecidableEq α] {approvals : MatchOptions.Confirmations}
  {board : Boards.Board01.SightBoard} {first : PlayerTurn.Journal α}
  {later : List (PlayerTurn.TurnLog α)} {result : Card.Result α}

def Repeated (first : PlayerTurn.Journal α) (later : List (PlayerTurn.TurnLog α))
    (piece : CounterId) : Prop :=
  ∃ log ∈ first.turn :: later, ∃ shots, Declarations log shots ∧
    ∃ shot ∈ shots, [piece,piece].Sublist (shot.sources.map Source.firingCounter)

/-- A declaration may be in any phase and on any turn, including an
    Appendix window triggered by movement. -/
theorem distinct (ok : Card.replay approvals board first later = some result)
    {log} (turn : log ∈ first.turn :: later) {shots} (window : Declarations log shots)
    {shot : Attack} (member : shot ∈ shots) : (shot.sources.map Source.firingCounter).Nodup := by
  have all := (Card.every_window ok turn window).2
  obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp member
  rw [List.flatMap_append,List.flatMap_cons] at all
  exact List.Nodup.sublist ((List.sublist_append_left _ _).trans
    (List.sublist_append_right _ _) |>.map Source.firingCounter) all

theorem repeated_rejected {piece : CounterId} (twice : Repeated first later piece)
    (approvals : MatchOptions.Confirmations) (board : Boards.Board01.SightBoard) :
    Card.replay approvals board first later = none := by
  cases h : Card.replay approvals board first later with
  | none => rfl
  | some out =>
    obtain ⟨_,turn,_,window,_,mem,sub⟩ := twice
    have dup := sub.nodup (distinct h turn window mem)
    simp at dup

/-- A new declaration needs opposition at the time of declaration.
    Resolution of an already committed Defensive Fire shot is separate. -/
theorem occupied {opts : MatchOptions} {fire : InfantryFire.Field shape}
    {units : InfantryMorale.Counters} {past : History (TurnHistory.Event α)}
    {plans : α → InfantryFire.Plan} {events : List (InfantryMorale.Event α)}
    {out : InfantryMorale.Record α} {side : Turn.PlayerTurn} {id : α}
    (legal : InfantryMorale.LegalPrep opts fire units plans past events out)
    (declared : .fire (.declare side id) ∈ events) :
    ∃ c ∈ fire.movement.roster.counters, c.profile.owner ≠ fire.movement.player ∧
      fire.movement.position c.id = some (plans id).target := by
  obtain ⟨_,_,step⟩ := legal.2.step_of_mem declared
  obtain ⟨_,⟨_,⟨c,mem,enemy⟩,_⟩,_⟩ := step
  obtain ⟨piece,here⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true,beq_iff_eq] at here
  exact ⟨c,piece,enemy,here.1.2⟩

theorem empty_rejected {id : α} {side : Turn.PlayerTurn}
    (declared : .fire (.declare side id) ∈ first.prep.events)
    (empty : ∀ i, Setup.position first.placements i ≠ some (first.prep.plans id).target)
    (approvals : MatchOptions.Confirmations) (board : Boards.Board01.SightBoard)
    (later : List (PlayerTurn.TurnLog α)) : Card.replay approvals board first later = none := by
  cases h : Card.replay approvals board first later with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,_,⟨_,⟨start,rally,_,⟨_,prep,_⟩,_⟩,_⟩,_⟩ := (Card.replay_iff ..).mp h
    obtain ⟨c,_,_,here⟩ := occupied prep declared
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := rally
    simp only [prepOpening] at here
    split at here
    · contradiction
    · exact (empty c.id here).elim

end OpenASL.Fire
