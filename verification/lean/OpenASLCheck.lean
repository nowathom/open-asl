import Boards.Board01.Standard
import Refinement.TypeScript.Proofs

open OpenASL.Compare

private def usage := "openASLCheck [BOARD_EXPORT [--inputs INPUTS]] [--witnesses] [--board] " ++
  "[--require-sound] [--require-complete] [--require-board] [--all]"

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  let (source, flags) := match args with
    | dir :: "--inputs" :: folder :: rest =>
      (some (dir, System.FilePath.mk folder), rest)
    | dir :: rest => if dir.startsWith "--" then (none, args)
                     else (some (dir, System.FilePath.mk "inputs"), rest)
    | [] => (none, [])
  unless flags.all (["--all","--witnesses","--board","--require-board","--require-sound","--require-complete"].contains ·) do
    throw (IO.userError usage)
  let board := Play.Boards.Board01.standard
  if let some (dir, inputs) := source then
    if dir.startsWith "--" || inputs.toString.startsWith "--" then
      throw (IO.userError usage)
    let image := inputs / "bd01.gif"
    let map := inputs / "bd01.map"
    for file in [image,map] do
      unless ← file.pathExists do
        throw (IO.userError s!"Missing {file}. Supply --inputs DIR after BOARD_EXPORT.")
    let imported ← Play.Boards.Board01.loadSight dir image map
    unless Play.Boards.Board01.SameData imported board do
      throw (IO.userError "Local playing data disagrees with the pinned Board 1")
  let includeBoard := flags.contains "--board" || flags.contains "--require-board"
  let args := #["tools/openasl/observe.mjs"] ++ (if includeBoard then #["--board"] else #[])
  let data ← IO.Process.output {cmd := "node", args}
  unless data.exitCode == 0 do throw (IO.userError data.stderr)
  let run : Run ← IO.ofExcept (Lean.Json.parse data.stdout >>= Lean.fromJson?)
  IO.ofExcept run.charts.check
  let result ← IO.ofExcept (compare run board)
  let offered := run.moves.countP (fun e => !e.selected && e.listed)
  let approved := run.moves.countP (fun e => e.error.isNone)
  IO.println s!"OpenASL {(run.revision.map (·.take 12)).getD "unrecognized source/runtime pair"}, archive {run.currentId.take 12}, {run.counters.length} counters"
  IO.println s!"Replayed {run.events} events from {run.transitions} accepted submissions per runtime"
  IO.println s!"IFT {run.charts.cells.length} lookups, {run.charts.columns.length} powers, Close Combat {run.charts.odds.length} pairs agree"
  IO.println s!"Quiet game {run.quiet.decisions.length} passes, {run.quiet.ended.length} phases, {run.quiet.winners.length} player-turn outcomes agree"
  IO.println s!"F5 reciprocal attacks agree on {run.combat.rolls.length} rolls and {run.combat.losses.length} casualty"
  IO.println s!"F5 pass offered {run.combat.offered}/2, both passed {run.combat.declined}, missing German attack pairs {run.combat.missing}/3"
  IO.println s!"Movement entries {approved}/{run.moves.length} accepted, {offered} offered by legalActions"
  IO.println s!"Prep Fire {run.shots.length} declarations, {run.shots.countP Shot.blocked} reported blocked"
  IO.println s!"Occupation {run.victory.trials.length} completed games, {run.victory.objectives.length} stone objectives, {result.winners.length} wrong winners"
  let sound := [("Wrong winner",result.winners),("Prep Fire",result.shots),("G6 shot",result.sight),
    ("MG penetration",run.edgeFire.discrepancies),("Four-step movement",result.roads),
    ("Leaderless group",result.group),("Unused movement bonus",result.stopped),
    ("Overstacked phase end",result.overfull),("Other phase end",result.finish),
    ("Other entry",result.other),("Cost",result.charge)]
  let complete := [("Missing entry",result.missing),("Missing road move",result.missingRoad),
    ("Missing release",result.missingEnd),
    ("Missing phase end",result.missingPhase)]
  let mut staticErrors := []
  if includeBoard then
    let some cells := run.board | throw (IO.userError "Missing board measurements")
    let geometry ← IO.ofExcept (compareBoard cells board)
    IO.println s!"Board {cells.length} hexes, {geometry.edges} directed edges, {geometry.correctRange} ranges agree"
    IO.println s!"Ground LOS {geometry.agree}/{geometry.correctRange} agree, OpenASL clear {geometry.clear}, near {geometry.near}"
    if flags.contains "--witnesses" && !geometry.witnesses then
      throw (IO.userError "Board measurements changed")
    staticErrors := geometry.groups
  for (label,errors) in staticErrors ++ sound ++ complete do
    let sample := if flags.contains "--all" then errors.reverse else errors.reverse.take 3
    IO.println s!"{label} discrepancies ({errors.length}) {sample}"
  IO.println s!"Alternative stops {result.alternate}, full legal turns exchanging squads {result.swap}"
  IO.println s!"Among offered moves, {result.offeredGroup} leaderless entries and {result.offeredStop} early stops"
  IO.println s!"Observed F3 pair {result.guards}, offered G3 stack {result.offered}"
  IO.println s!"J2 destruction, Lean accepts the full turn, OpenASL {run.destroyError.getD "accepts"}"
  IO.println s!"G3 and E4 through F3, Lean accepts, OpenASL refusals {run.links.errors.countP Option.isSome}/2"
  if flags.contains "--witnesses" then
    unless run.transitions == 2084 && run.events == 14145 do
      throw (IO.userError "The recorded submission or event counts changed")
    unless run.edgeFire.witness && run.edgeFire.discrepancies.length == 1 do
      throw (IO.userError "The J2–K4 penetration counterexample changed")
    unless run.victory.witnesses && result.winners.length == 3 do
      throw (IO.userError "The building control counterexamples changed")
    IO.ofExcept (run.alternate.witnesses result.sight)
    unless (run.roads.zip [OpenASL.Road.Exit.a5,.a6]).all (fun (t,x) => t.witness x) &&
        result.roads.length == 2 && result.roads.all (·.endsWith "OpenASL 4 vs Lean 4½ MF") do
      throw (IO.userError "Four-step movement counterexamples not reproduced")
    unless result.missingLink && run.links.errors == [some OpenASL.Links.refusal,some OpenASL.Links.refusal] &&
        run.links.directed == some OpenASL.Links.refusal &&
        run.links.firing == some (OpenASL.Links.leader ++ " has no inherent FP to fire") do
      throw (IO.userError "The leader-link counterexample changed")
    unless run.revision.isSome do
      throw (IO.userError s!"Unverified source {run.sourceId} or runtime {run.currentId}")
    unless run.combat.declined && run.combat.offered == 2 && run.combat.missing == 3 &&
        run.combat.attempts.all (·.error == some OpenASL.Contest.refusal) &&
        run.combat.rolls.map CombatRoll.dice == [[2,6],[1,3]] && run.combat.losses == [run.combat.mover] do
      throw (IO.userError "Close Combat counterexamples not reproduced")
    unless run.shots.length == 47 && run.shots.countP Shot.blocked == 33 &&
        run.shots.countP (·.label == "offered") == 43 && run.shots.any (·.label == "mixed") &&
        result.shots.length == 3 && ["empty","duplicate squad","duplicate MMG"].all
          (fun label => result.shots.any (fun s => s.startsWith label && (s.splitOn "Illegal declaration").length == 2)) do
      throw (IO.userError "Prep Fire counterexamples not reproduced")
    unless run.moves.length == 378 && approved == 378 && offered == 186 &&
        result.offeredGroup == 24 && result.offeredStop == 18 && result.group.length == 144 &&
        result.stopped.length == 90 && result.overfull.length == 26 && result.alternate == 26 &&
        result.charge.isEmpty && result.finish.isEmpty && result.other.isEmpty &&
        complete.all (·.2.isEmpty) && result.guards && result.offered &&
        result.fullF3 && result.swap == result.alternate &&
        run.destroyError == some OpenASL.Destroy.refusal do
      throw (IO.userError "The source counterexamples were not reproduced")
  if flags.contains "--require-board" && staticErrors.any (fun e => !e.2.isEmpty) then return 1
  if flags.contains "--require-sound" && (run.combat.declined || sound.any (fun e => !e.2.isEmpty)) then return 1
  if flags.contains "--require-complete" && (run.combat.missing != 0 || result.missingDestroy ||
      result.missingLink || complete.any (fun e => !e.2.isEmpty)) then return 1
  return 0
