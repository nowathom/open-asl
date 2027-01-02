import Boards.Board01.Standard
import Refinement.TypeScript.Movement

namespace OpenASL.Road
open Play SL1 Movement

inductive Exit where
  | a5 | a6
  deriving Repr, DecidableEq

def Exit.destination : Exit → Hex
  | .a5 => ⟨0,5⟩
  | .a6 => ⟨0,6⟩

def e4 : Hex := ⟨4,2⟩
def d4 : Hex := ⟨3,3⟩
def c5 : Hex := ⟨2,4⟩
def b5 : Hex := ⟨1,5⟩
def squad : CounterId := ⟨50⟩

def leg (a b : Hex) : Step := {movers := [squad],origin := a,destination := b}

def earlier : List Event := [.enter (leg e4 d4),.enter (leg d4 c5),.enter (leg c5 b5)]

def path (x : Exit) := earlier ++ [Event.enter (leg b5 x.destination)]

def Tariff (price : Hex → Hex → Option MovementFactors) (x : Exit) : Prop :=
  price e4 d4 = some 2 ∧ price d4 c5 = some 1 ∧ price c5 b5 = some .half ∧
  price b5 x.destination = some 1

instance (price : Hex → Hex → Option MovementFactors) (x : Exit) : Decidable (Tariff price x) := by
  unfold Tariff
  infer_instance

abbrev Field := Definition Turn.PlayerTurn

theorem charges (d : Field) (x : Exit) (tariff : Tariff d.cost x) :
    (replay d earlier).spent squad = .plusHalf 3 ∧ (replay d (path x)).spent squad = .plusHalf 4 := by
  obtain ⟨a,b,c,e⟩ := tariff
  simp [path,earlier,replay,record,leg,a,b,c,e,initial]
  exact ⟨rfl,rfl⟩

theorem over_budget (d : Field) (x : Exit) (tariff : Tariff d.cost x)
    (kind : d.kind squad = some .squad) (ordinary : d.berserkAtStart squad = false)
    (later : List Event) : ¬ Valid (rules d) (path x ++ later) := by
  intro valid
  have allowed := (check_iff_valid d (path x)).mpr (valid_prefix _ valid)
  have limit := solo_squad_budget d earlier (leg b5 x.destination) squad allowed rfl kind
  have normal : (replay d earlier).berserk squad = false := ordinary
  have noLoad : (replay d (path x)).transported = [] := rfl
  change (replay d (path x)).charged d squad ≤ _ at limit
  rw [State.charged,(charges d x tariff).2,normal,noLoad] at limit
  have free : portageCost d [] squad = 0 := by
    unfold portageCost
    rw [kind]
    rfl
  rw [free] at limit
  exact (by decide : ¬MovementFactors.plusHalf 4 ≤ 4) limit

def Observed (first : PlayerTurn.Journal α) (x : Exit) : Prop :=
  first.rally = [] ∧ first.prep.events = [] ∧
  ∃ phase shots later, first.defense = .basic phase shots ∧ movementSteps phase = some (path x ++ later)

def price (board : Boards.Board01.SightBoard) (edition : RulesEdition) :=
  (movementBoard board Card.playable).entryCostUsing edition.tables.infantryEntry

open Boards.Board01 in
theorem standard_tariff (x : Exit) : Tariff (price standard .squadLeaderFourth) x := by
  simp only [Tariff, price, Movement.Board.entryCostUsing, movementBoard, standard_crossing,
    standard_cell]
  cases x <;> decide +kernel

theorem excluded [DecidableEq α] {first : PlayerTurn.Journal α}
    {board : Boards.Board01.SightBoard} {x : Exit} (tariff : Tariff (price board .squadLeaderFourth) x)
    (observed : Observed first x) (approvals : MatchOptions.Confirmations)
    (later : List (PlayerTurn.TurnLog α)) : Card.replay approvals board first later = none := by
  cases h : Card.replay approvals board first later with
  | none => rfl
  | some _ =>
    exfalso
    obtain ⟨choice,_,_,_,⟨_,⟨start,rally,prep,fire,_,defense,_⟩,_⟩,_⟩ := (Card.replay_iff ..).mp h
    obtain ⟨quiet,unused,phase,shots,rest,kind,mapped⟩ := observed
    change first.turn.defense = _ at kind
    change first.turn.prep.events = _ at unused
    rw [kind] at defense
    rw [quiet] at rally
    rw [unused] at fire
    obtain ⟨_,⟨_,moves,_⟩,_⟩ := defense
    obtain ⟨_,_,_,_,actual,valid⟩ := (checkMovementPhase_iff ..).mp moves
    rw [mapped] at actual
    cases actual
    refine over_budget prep.fire.movement x ?_ ?_ ?_ rest valid
    · obtain ⟨_,_,_,_,_,rfl⟩ := fire
      have costs : ∀ edition, Tariff (price board edition) x := by
        intro edition
        cases edition
        exact tariff
      exact costs choice.edition
    · obtain ⟨_,_,_,_,_,_,_,rfl⟩ := rally
      obtain ⟨_,_,_,_,_,rfl⟩ := fire
      refine Movement.after_capture (edition := choice.edition) rfl ?_
      intro edition
      cases edition
      decide +kernel
    · obtain ⟨_,_,_,_,_,⟨_,_,_,rs⟩,_,rfl⟩ := rally
      cases rs
      obtain ⟨_,⟨_,ps⟩,_,_,_,rfl⟩ := fire
      cases ps
      rfl

end OpenASL.Road
