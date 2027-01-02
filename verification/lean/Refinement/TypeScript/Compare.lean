import Refinement.TypeScript.Combat
import Refinement.TypeScript.MoveStep
import Refinement.TypeScript.Deployment
import Refinement.TypeScript.LinkDecision
import Refinement.TypeScript.Alternate
import Refinement.TypeScript.Board
import Refinement.TypeScript.RoadTrial
import Refinement.TypeScript.EdgeTrial

namespace OpenASL.Compare
open Lean Play SL1

structure LinkAttempt where
  g3 : String
  e4 : String
  leader : String
  target : String
  errors : List (Option String)
  directed : Option String
  firing : Option String
  deriving FromJson

private def checkLinks (trial : LinkAttempt) (start : Start) (items : Counters) : Except String Bool := do
  let a ← identifyUnit items trial.g3
  let b ← identifyUnit items trial.e4
  let link ← identifyUnit items trial.leader
  let mut projected : InfantryFire.Plan := {
    target := ← site trial.target
    sources := [.inherent a,.inherent b]
    links := [link]
    originFloor := fun _ => .ground
    targetFloor := .ground }
  unless trial.g3 == Links.g3 && trial.e4 == Links.e4 && trial.leader == Links.leader &&
      projected.toAttack == Links.attack && projected.links == Links.plan.links &&
      trial.errors.length == 2 do throw "The leader-link command changed"
  unless Links.allows start projected do throw "Lean refused the linked declaration"
  projected := {projected with links := []}
  if Links.allows start projected then throw "Lean accepted the disconnected control"
  return trial.errors.all Option.isSome

structure Run where
  currentId : String
  sourceId : String
  transitions : Nat
  events : Nat
  combat : Combat
  charts : Charts
  quiet : QuietGame
  victory : VictoryTrials
  edgeFire : EdgeTrial
  links : LinkAttempt
  alternate : Alternate
  board : Option (List CellObservation)
  roads : List RoadTrial
  shots : List Shot
  counters : List Item
  moves : List Entry
  destroyError : Option String
  deriving FromJson

/-- Independently fingerprinted source trees and selected archive bytes.
    A known archive alone cannot identify edited TypeScript. -/
def Run.revision (r : Run) : Option String :=
  match r.sourceId, r.currentId with
  | "4c9c17f9d7f9c82c5843c17c5c09183a65b9bfb884dd8740948a4f80d75f3fe6",
    "4f7a179cf267c1ac153cdf5735792f650104cb607e9c0867ef8ba5583f60cfee" =>
      some "5ec15182ece41d3df5fc46211fe1ad3f7816c637"
  | "8fed5a3c8954a025e2891df5ab2e6484fd9bfcfd316a327f0557c525fd58e0c3",
    "af4cd9350889b92b5fb09e4986f6e24684bdbeab7d998352470a1a3558788ed2" =>
      some "0038b69b2d9dea6548da88681794183cb7b677e2"
  | _, _ => none

structure Result where
  winners : List String := []
  shots : List String := []
  sight : List String := []
  roads : List String := []
  missingRoad : List String := []
  group : List String := []
  stopped : List String := []
  missing : List String := []
  missingEnd : List String := []
  missingPhase : List String := []
  missingDestroy : Bool := false
  missingLink : Bool := false
  overfull : List String := []
  finish : List String := []
  alternate : Nat := 0
  swap : Nat := 0
  fullF3 : Bool := false
  offeredGroup : Nat := 0
  offeredStop : Nat := 0
  other : List String := []
  charge : List String := []
  guards : Bool := false
  offered : Bool := false

private def swap (board : Boards.Board01.SightBoard) (placed : Setup.Log Turn.PlayerTurn)
    (step : Play.Movement.Step) (items : Counters) : Bool :=
  items.any fun (id,c) =>
    c.kind == "squad" && Setup.position placed id == some step.destination &&
    let back : Play.Movement.Step := {movers := [id],origin := step.destination,destination := step.origin}
    (replayTurn board placed [] [.enter .first step,.release .first,.enter .first back,.release .first]).any
      fun out => out.state.field.position id == some step.origin &&
        step.movers.all (fun m => out.state.field.position m == some step.destination)

private def checkOrder (board : Boards.Board01.SightBoard) (placed : Setup.Log Turn.PlayerTurn)
    (items : Counters) : Except String Unit := do
  unless (← identifyUnit items Destroy.holder) == ⟨34⟩ &&
      (← identifyUnit items Destroy.weapon) == ⟨35⟩ do throw "J2 counter mapping changed"
  let some out := replayTurn board placed [Destroy.order] []
    | throw "Lean refused the J2 destruction history"
  unless out.state.weapon ⟨35⟩ == some .eliminated && (out.state.field.position ⟨35⟩).isNone &&
      out.state.field.position ⟨34⟩ == some Destroy.j2 do throw "Unexpected J2 result"

private def fireWitness (items : Counters) (placed : Setup.Log Turn.PlayerTurn)
    (shot : Shot) (x : Fire.Example) : Except String Unit := do
  let plan ← shot.plan items
  let sources := plan.sources.map FireDeclaration.Source.firingCounter
  unless shot.units == x.units && shot.sw == x.weapons && shot.target == x.target &&
      shot.directors.isEmpty && shot.eighths == some (8 * x.fp.toNat) && !shot.blocked do
    throw s!"Unexpected public attack for {shot.label}"
  match x with
  | .emptyHex =>
    unless plan.target == ⟨5,2⟩ && sources == [⟨41⟩] &&
        items.all (fun p => Setup.position placed p.1 != some plan.target) do
      throw "Expected a shot from F3 into empty F4"
  | .repeatedSquad =>
    unless sources == [⟨41⟩,⟨41⟩] do throw "Expected two uses of the same squad in F3"
  | .repeatedGun =>
    unless sources == [⟨35⟩,⟨35⟩] do throw "Expected two uses of the same MMG in J2"

def compare (run : Run) (board : Boards.Board01.SightBoard) : Except String Result := do
  unless Card.boardMatches board do throw "SL1 board check failed"
  let items ← identify run.counters
  let placed ← place items
  unless placed == Deployment.placements do throw "The submitted setup differs from the proved placement log"
  checkOrder board placed items
  run.quiet.check board placed
  run.combat.check board placed items
  run.edgeFire.check board items placed
  let some prep := prepare board placed | throw "OpenASL opening failed card validation"
  let d := prep.fire.movement
  let valid := MatchOptions.checkMovementPhase {} d prep.past
  let (roads,missingRoad) ← roadChecks run.roads items placed board prep
  let mut report : Result := {
    missingDestroy := run.destroyError.isSome, sight := ← run.alternate.check board
    roads, missingRoad, winners := ← run.victory.check board items placed }
  let some opening := afterRally (AttackId := Nat) {} [1] (Card.opening .squadLeaderFourth board)
      placed (fireBoard board Card.playable) Card.data [] | throw "Illegal Rally"
  report := {report with missingLink := ← checkLinks run.links opening items}
  for shot in run.shots do
    match shot.label with
    | "empty" => fireWitness items placed shot .emptyHex
    | "duplicate squad" => fireWitness items placed shot .repeatedSquad
    | "duplicate MMG" => fireWitness items placed shot .repeatedGun
    | _ => pure ()
    match shot.check opening items with
    | .error msg => report := {report with shots := (shot.summary items ++ " " ++ msg) :: report.shots}
    | .ok _ => pure ()
  for move in run.moves do
    let step ← translate items move
    let tag := s!"{step.movers.map CounterId.serial} {move.origin}→{move.target}"
    let phase := [TurnHistory.Event.enter (AttackId := Nat) .first step]
    let shortcut := !move.selected && move.listed
    if let some reason := move.error then
      if valid phase then report := {report with missing := (tag ++ " " ++ reason) :: report.missing}
      continue
    if !valid phase then
      if step.movers.length > 1 && step.movers.all (fun id => d.kind id == some .squad) then
        report := {report with
          group := tag :: report.group
          offeredGroup := report.offeredGroup + (if shortcut then 1 else 0)
          guards := report.guards || (move.selected && move.released && step == Movement.guards)
          offered := report.offered || (shortcut && move.released && step == Movement.offeredGuards)}
      else report := {report with other := tag :: report.other}
      continue
    let some cost := d.cost step.origin step.destination | throw s!"No entry cost at {tag}"
    if cost.ticks != move.ticks then
      report := {report with charge := s!"{tag} {mf move.ticks} vs {mf cost.ticks} MF" :: report.charge}
    let release := valid (phase ++ [.release .first])
    let closes := valid (phase ++ [.finish .movement])
    if release && !move.released && move.stopped then
      report := {report with
        alternate := report.alternate + 1
        swap := report.swap + (if swap board placed step items then 1 else 0)}
    if release && !move.released && !move.stopped then
      report := {report with missingEnd := tag :: report.missingEnd}
    if closes && !move.finished then
      report := {report with missingPhase := tag :: report.missingPhase}
    if move.finished && !closes && release then
      let moved := Play.Movement.replay d [.enter step]
      if Stacking.check (moved.controlled d) moved.position then
        report := {report with finish := tag :: report.finish}
      else
        report := {report with
          overfull := tag :: report.overfull
          fullF3 := report.fullF3 || (move.units == ["ru.9.0.ru.628.4"] &&
            move.origin == "1G3" && move.target == "1F3" && !move.released && move.stopped)}
    if (move.released || move.stopped || move.finished) && !release then
      let moved := Play.Movement.replay d [.enter step]
      unless !decide (moved.MayStop d) && moved.canRelease d do
        throw s!"Unexpected cause for release refusal at {tag}"
      report := {report with
        stopped := tag :: report.stopped
        offeredStop := report.offeredStop + (if shortcut then 1 else 0)}
  return report

end OpenASL.Compare
