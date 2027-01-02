import Refinement.TypeScript.RoadDecision
import Refinement.TypeScript.Translation
import Refinement.TypeScript.Board

namespace OpenASL.Compare
open Lean Play SL1

structure Choice where
  id : String
  offered : Bool
  error : Option String
  deriving FromJson

structure RoadStep extends Choice where
  «from» : String
  to : String
  road : Bool
  spent : Nat
  deriving FromJson

structure RoadTrial where
  unit : String
  target : String
  start : Choice
  steps : List RoadStep
  release : Option Choice
  finish : Option Choice
  deriving FromJson

def Choice.taken (choice : Choice) (id : String) : Bool :=
  choice.id == id && choice.offered && choice.error.isNone

def RoadTrial.witness (run : RoadTrial) (x : Road.Exit) : Bool :=
  run.target == x.name && run.unit == Road.unit && run.start.taken "d129" &&
    run.steps.length == 4 && (run.steps.zip (Road.walk x)).all (fun (step,e) =>
      step.taken e.decision && step.from == e.route.fromSite && step.to == e.route.toSite) &&
    run.steps.map (·.road) == [false,false,true,true] &&
    run.steps.map (fun s => (s.to,s.spent)) == (Road.expected x).map (fun (h,c) => (h,c.ticks)) &&
    run.release.any (·.taken "d160") && run.finish.any (·.taken "d164")

def roadChecks (runs : List RoadTrial) (items : Counters) (placed : Setup.Log Turn.PlayerTurn)
    (board : Boards.Board01.SightBoard) (prep : DefensiveFire.AfterPrep Boards.Board01.Footprint Nat) :
    Except String (List String × List String) := do
  let d := prep.fire.movement
  let valid := MatchOptions.checkMovementPhase {} d prep.past
  unless runs.length == 2 do throw "Expected A5 and A6 route observations"
  let mut extra := []
  let mut missing := []
  for (run,x) in runs.zip [Road.Exit.a5,.a6] do
    let id ← identifyUnit items run.unit
    unless id == Road.squad && Setup.position placed id == some Road.e4 &&
        run.target == x.name && d.kind id == some .squad && !d.berserkAtStart id &&
        decide (Road.Tariff d.cost x) && decide (Road.Tariff (Road.price board .squadLeaderFourth) x) do
      throw "Road witness inputs changed"
    let tag := s!"1E4→1D4→1C5→1B5→{run.target}"
    if let some error := run.start.error then
      missing := (tag ++ " " ++ error) :: missing
      continue
    let mut phase := []
    for step in run.steps do
      let action := Road.leg (← site step.from) (← site step.to)
      phase := phase ++ [TurnHistory.Event.enter (AttackId := Nat) .first action]
      let some steps := movementSteps phase | throw "Cannot project movement steps"
      unless steps = (Road.path x).take steps.length do throw "Changed route"
      if let some error := step.error then
        if valid phase then missing := (tag ++ " " ++ error) :: missing
        break
      let spent := (Play.Movement.replay d steps).charged d id
      if !valid phase || step.spent != spent.ticks then
        extra := s!"{tag} at {step.to}, OpenASL {mf step.spent} vs Lean {mf spent.ticks} MF" :: extra
        break
  return (extra,missing)

end OpenASL.Compare
