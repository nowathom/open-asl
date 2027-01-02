import Refinement.TypeScript.QuietGame
import Refinement.TypeScript.Building

namespace OpenASL.Compare
open Lean Play SL1

structure Walk where
  turn : Nat
  attacker : String
  unit : String
  origin : String
  steps : List String
  ticks : List Nat
  deriving FromJson

structure SiteGroup where
  id : String
  side : String
  sites : List String
  deriving FromJson

structure Location where
  id : String
  hex : String
  deriving FromJson

structure Occupation where
  winner : String
  positions : List Location
  ended : List Moment
  moves : List Walk
  owners : List String
  deriving FromJson

structure VictoryTrials where
  objectives : List SiteGroup
  trials : List Occupation
  deriving FromJson

def Walk.phase (board : Boards.Board01.SightBoard) (items : Counters)
    (turn : Nat) (actor : Turn.PlayerTurn) (moves : List Walk) :
    Except String (List (TurnHistory.Event Nat Play.Movement.Step)) := do
  let price := (movementBoard board Card.playable).entryCostUsing RulesEdition.squadLeaderFourth.tables.infantryEntry
  let mut phase := []
  for move in moves do
    unless move.attacker == side actor && move.turn == turn &&
        move.steps.length == move.ticks.length do throw "Unexpected movement phase"
    let mut origin := move.origin
    let mut paid := 0
    for (target,ticks) in move.steps.zip move.ticks do
      let step ← translateStep items [move.unit] origin target
      let some cost := price step.origin step.destination | throw "Missing entry cost"
      paid := paid + cost.ticks
      unless paid == ticks do throw s!"Unexpected movement cost at {target}"
      phase := phase ++ [TurnHistory.Event.enter (AttackId := Nat) actor step]
      origin := target
    phase := phase ++ [.release actor]
  return phase

def Occupation.replay (game : Occupation) (board : Boards.Board01.SightBoard) (items : Counters)
    (placed : Setup.Log Turn.PlayerTurn) : Except String (Card.Result Nat) := do
  let clock := (List.range (Card.playerTurns * 8)).map Turn.opening.after
  unless game.ended == clock.map moment && game.moves.length == 10 do throw "Unexpected sequence of turns"
  let first := journal placed [] []
  let german := journal placed [] (← Walk.phase board items 1 .second (game.moves.take 8))
  let russian := journal placed [] (← Walk.phase board items 2 .first (game.moves.drop 8))
  let later := [german.turn,russian.turn] ++ List.replicate 7 first.turn
  let some out := Card.replay [(.first,{}),(.second,{})] board first later
    | throw "Lean refused the ten-turn occupation history"
  unless (game.positions.map (·.id)).isPerm (items.map (·.2.id)) do throw "Changed counter set"
  for p in game.positions do
    let id ← identifyUnit items p.id
    unless out.state.field.position id == some (← site p.hex) && out.state.weapon id == Card.data.weapon id do
      throw s!"End position or weapon status differs for {p.id}"
  return out

private def visits : List (Victory.Visitor × Victory.Visitor) :=
  [(.leader,.leader),(.leader,.squad),(.squad,.leader),(.squad,.squad)]

private def checkVisitor (move : Walk) (items : Counters) (site : Victory.Objective)
    (visitor : Victory.Visitor) : Except String Unit := do
  let id ← identifyUnit items move.unit
  let (origin,via) := match site with
    | .f5 => ("1F3","1F4")
    | .k5 => ("1J2","1J3")
  unless id == site.leanId visitor && move.unit == site.mover visitor && move.origin == origin &&
      move.steps == [via,site.arrival] do throw s!"Unexpected visitor to {site.arrival}"

def VictoryTrials.check (game : VictoryTrials) (board : Boards.Board01.SightBoard)
    (items : Counters) (placed : Setup.Log Turn.PlayerTurn) : Except String (List String) := do
  unless game.objectives.length == Victory.objectives.length && game.trials.length == visits.length do
    throw "Changed victory conditions or missing trial"
  for (group,home) in game.objectives.zip Victory.objectives do
    unless group.id == Victory.key home && group.side == side home.defender &&
        group.sites.isPerm (home.names.map ("1" ++ ·)) do
      throw s!"Starting side or footprint changed for {group.id}"
  let mut errors := []
  for (trial,(f,k)) in game.trials.zip visits do
    let out ← trial.replay board items placed
    let [left,right] := trial.moves.drop 8 | throw "Missing Russian entries"
    checkVisitor left items .f5 f
    checkVisitor right items .k5 k
    unless (trial.moves.take 4).all (fun m => m.origin == "1F5" && m.steps == ["1E5"]) &&
        ((trial.moves.drop 4).take 4).all (fun m => m.origin == "1K5" && m.steps == ["1K6"]) do
      throw "Changed German withdrawals"
    unless decide (Victory.TwoCaptures out.state) && out.winner == some .first do
      throw "Unexpected occupation or squad totals after the final turn"
    if out.winner.map side != some trial.winner then
      errors := s!"F5 {f.kind}, K5 {k.kind}, OpenASL {trial.winner} vs Lean ru" :: errors
  return errors

def VictoryTrials.witnesses (game : VictoryTrials) : Bool :=
  game.trials.length == visits.length && (game.trials.zip visits).all fun (trial,(f,k)) =>
    trial.owners == Victory.owners (f == .squad) (k == .squad) &&
      trial.winner == (if f == .squad && k == .squad then "ru" else "ge")

end OpenASL.Compare
