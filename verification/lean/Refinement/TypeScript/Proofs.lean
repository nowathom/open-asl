import Lean.Util.CollectAxioms
import Refinement.TypeScript.Outcome
import Refinement.TypeScript.Compare
import Refinement.TypeScript.Infantry
import Refinement.TypeScript.PhaseEnd
import Refinement.TypeScript.Events
import Refinement.TypeScript.FirePrefix

open Lean in
set_option maxHeartbeats 10000000 in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`Refinement, `Agreement, `TypeScriptFragment].contains mod.getRoot then
      for info in data.constants do
        if info.isTheorem then roots := roots.push info.name
  unless roots.contains ``Refinement.agreement && roots.contains ``TypeScript.sortedNames_perm &&
      roots.contains ``OpenASL.MoveStep.unsound && roots.contains ``OpenASL.Deployment.missing &&
      roots.contains ``OpenASL.EdgeFire.selected && roots.contains ``OpenASL.EdgeFire.crossing &&
      roots.contains ``OpenASL.EdgeFire.incomplete && roots.contains ``OpenASL.EdgeFire.unsound &&
      roots.contains ``OpenASL.Events.fold_exact && roots.contains ``OpenASL.Events.journal_exact &&
      roots.contains ``OpenASL.Submission.refused && roots.contains ``OpenASL.Submission.approved &&
      roots.contains ``OpenASL.Deployment.standard_missing && roots.contains ``OpenASL.Links.standard_missing &&
      roots.contains ``OpenASL.Links.incomplete && roots.contains ``OpenASL.Contest.unsound &&
      roots.contains ``OpenASL.Contest.incomplete && roots.contains ``OpenASL.Contest.agreed &&
      roots.contains ``OpenASL.Fire.prefix_rejected && roots.contains ``OpenASL.Fire.submitted_duplicate &&
      roots.contains ``OpenASL.Fire.unsound && roots.contains ``OpenASL.Destroy.incomplete &&
      roots.contains ``OpenASL.Geometry.map_distance && roots.contains ``OpenASL.Geometry.neighbors_exact &&
      roots.contains ``OpenASL.Geometry.on_board && roots.contains ``OpenASL.SightLine.unsound &&
      roots.contains ``OpenASL.SightLine.standard_unsound && roots.contains ``OpenASL.SightLine.standard_discrepancy &&
      roots.contains ``OpenASL.Road.standard_unsound && roots.contains ``OpenASL.Road.standard_discrepancy &&
      roots.contains ``OpenASL.SightLine.trace && roots.contains ``OpenASL.SightLine.proceeds &&
      roots.contains ``OpenASL.Road.unsound && roots.contains ``OpenASL.Road.control &&
      roots.contains ``OpenASL.PhaseEnd.four_squads && roots.contains ``OpenASL.Tables.resolve_exact &&
      roots.contains ``OpenASL.Tables.Close.kill_iff && roots.contains ``OpenASL.Tables.Close.apply_exact &&
      roots.contains ``OpenASL.Tables.Close.every_roll && roots.contains ``OpenASL.Victory.score_exact &&
      roots.contains ``OpenASL.Victory.award_iff && roots.contains ``OpenASL.Victory.all_endings &&
      roots.contains ``OpenASL.Victory.qualifies && roots.contains ``OpenASL.Victory.visited &&
      roots.contains ``OpenASL.Victory.capture_iff && roots.contains ``OpenASL.Victory.retained &&
      roots.contains ``OpenASL.Victory.strengths_exact && roots.contains ``OpenASL.Victory.swing_exact &&
      roots.contains ``OpenASL.Victory.wrong_winner && roots.contains ``OpenASL.Victory.unsound do
    throwError "Incomplete set of imported refinement proofs"
  let (_, report) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for assumption in report.axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains assumption do
      throwError "Unexpected assumption in refinement proofs {assumption}"
