import Agreement
import Scenarios.SL1Victory

namespace OpenASL.Movement
open Play SL1

/-- An infantry entry is one event, with all the pieces the player
    moved together. Splitting it would change the defensive-fire history. -/
theorem one_squad {d : Movement.Definition Turn.PlayerTurn} {state : Movement.State}
    {step : Movement.Step} {cost : MovementFactors} (entry : Movement.CanEnter d state step cost)
    (squads : ∀ id ∈ step.movers, d.kind id = some .squad) :
    step.movers.length = 1 := by
  obtain ⟨nonempty,_,_,_,_,⟨_,formation⟩,_⟩ := entry
  rcases formation with (solo | ⟨_,count,_⟩) | ⟨_,_,leaders,_⟩
  · exact solo
  · have zero : step.movers.countP (fun id => d.kind id == some .leader) = 0 :=
      List.countP_eq_zero.mpr (fun id member => by simp [squads id member])
    rw [zero] at count
    contradiction
  · obtain ⟨id,member⟩ := List.exists_mem_of_ne_nil _ nonempty
    have leader := (leaders id member).1
    simp [squads id member] at leader

theorem in_history {d : Movement.Definition Turn.PlayerTurn} {step : Movement.Step}
    {events : List Movement.Event} (valid : Valid (Movement.rules d) events)
    (entered : .enter step ∈ events) (squads : ∀ id ∈ step.movers, d.kind id = some .squad) :
    step.movers.length = 1 := by
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp entered
  obtain ⟨_,next⟩ := (valid_append_iff ..).mp valid
  cases next with
  | cons allowed _ =>
    obtain ⟨_,_,_,entry⟩ := allowed
    exact one_squad entry squads

def CardSquad (id : CounterId) : Prop :=
  ∀ edition, ∃ c ∈ (Card.roster edition).counters, c.id = id ∧ c.profile.kind = .squad

/-- Basic defensive fire is the procedure offered by the current fork.
    The prefix can end at the entry itself. No finish or result is assumed. -/
def OpeningEntry (step : Movement.Step) : Prop :=
  ∃ (α : Type) (dec : DecidableEq α) (options : MatchOptions) (board : Boards.Board01.SightBoard) (journal : PlayerTurn.Journal α)
      (start : AfterRally Boards.Board01.Footprint α) (prep : DefensiveFire.AfterPrep Boards.Board01.Footprint α)
      (phase : List (TurnHistory.Event α Movement.Step)) (steps : List Movement.Event),
    letI := dec
    options.defensiveFire = .basic ∧
    LegalAfterRally options [1] (Card.opening options.edition board) journal.placements
      (fireBoard board Card.playable) Card.data journal.rally start ∧
    DefensiveFire.LegalAfterPrep options start.fire start.counters (movementBoard board Card.playable)
      start.past journal.prep.plans journal.prep.events prep ∧
    options.checkMovementPhase prep.fire.movement prep.past phase = true ∧
    movementSteps phase = some steps ∧ .enter step ∈ steps

def ObservedEntry (journal : PlayerTurn.Journal α) (step : Movement.Step) : Prop :=
  ∃ phase fire steps, journal.defense = .basic phase fire ∧
    movementSteps phase = some steps ∧ .enter step ∈ steps

theorem from_card [DecidableEq α] {approvals : MatchOptions.Confirmations}
    {board : Boards.Board01.SightBoard} {first : PlayerTurn.Journal α}
    {later : List (PlayerTurn.TurnLog α)} {result : Card.Result α} {step : Movement.Step}
    (ok : Card.replay approvals board first later = some result)
    (entry : ObservedEntry first step) : OpeningEntry step := by
  obtain ⟨choice,_,_,_,⟨_,⟨start,rally,prep,fire,_,defense,_⟩,_⟩,_⟩ := (Card.replay_iff ..).mp ok
  obtain ⟨phase,d,steps,kind,mapped,mem⟩ := entry
  change first.turn.defense = _ at kind
  rw [kind] at defense
  obtain ⟨_,⟨basic,moves,_⟩,_⟩ := defense
  exact ⟨α,inferInstance,choice,board,first,start,prep,phase,steps,basic,rally,fire,moves,mapped,mem⟩

theorem after_capture {d : Movement.Definition Turn.PlayerTurn} {edition : RulesEdition}
    {position : Stacking.Position} {status : CounterId → Morale.Condition}
    (roster : d.roster = Capture.settle (Card.roster edition) position status)
    {id : CounterId} (squad : CardSquad id) : d.kind id = some .squad := by
  obtain ⟨c,mem,rfl,kind⟩ := squad edition
  unfold Movement.Definition.kind
  rw [roster,Capture.settled_piece _ _ _ c mem]
  exact congrArg some kind

theorem opening_entry {step : Movement.Step} (entry : OpeningEntry step)
    (squads : ∀ id ∈ step.movers, CardSquad id) : step.movers.length = 1 := by
  obtain ⟨α,dec,opts,board,log,start,prep,phase,steps,_,rally,fire,checked,mapped,mem⟩ := entry
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := rally
  obtain ⟨_,_,_,_,_,rfl⟩ := fire
  obtain ⟨_,_,_,_,actual,valid⟩ := (checkMovementPhase_iff ..).mp checked
  rw [mapped] at actual
  cases actual
  refine in_history valid mem (fun id hi => ?_)
  exact after_capture (edition := opts.edition) rfl (squads id hi)

def guards : Movement.Step :=
  { movers := [⟨41⟩,⟨42⟩], origin := ⟨5,1⟩, destination := ⟨5,2⟩ }

def offeredGuards : Movement.Step :=
  { movers := [⟨44⟩,⟨45⟩,⟨46⟩], origin := ⟨6,0⟩, destination := ⟨7,-1⟩ }

theorem offered_rejected : ¬OpeningEntry offeredGuards := by
  have squad : ∀ id ∈ offeredGuards.movers, CardSquad id := by
    intro id mem edition
    cases edition
    simp [offeredGuards] at mem
    rcases mem with rfl | rfl | rfl <;> decide +kernel
  intro allowed
  exact (by decide : offeredGuards.movers.length ≠ 1) (opening_entry allowed squad)

theorem guards_rejected : ¬OpeningEntry guards := by
  have squad : ∀ id ∈ guards.movers, CardSquad id := by
    intro id mem edition
    cases edition
    simp [guards] at mem
    rcases mem with rfl | rfl <;> decide +kernel
  intro allowed
  exact (by decide : guards.movers.length ≠ 1) (opening_entry allowed squad)

theorem no_completion [DecidableEq α] {first : PlayerTurn.Journal α}
    {step : Movement.Step} (illegal : ¬OpeningEntry step) (entry : ObservedEntry first step) (approvals : MatchOptions.Confirmations)
    (board : Boards.Board01.SightBoard) (later : List (PlayerTurn.TurnLog α)) :
    Card.replay approvals board first later = none := by
  cases h : Card.replay approvals board first later with
  | none => rfl
  | some _ => exact (illegal (from_card h entry)).elim

/-- Acceptance of this step in a fresh game is an observation of the
    running engine. The refusal is independent of every later decision. -/
theorem unsound_if_accepted {accepted : Movement.Step → Prop} (observed : accepted guards) :
    ¬Refinement.Sound accepted OpeningEntry :=
  fun sound => guards_rejected (sound _ observed)

end OpenASL.Movement
