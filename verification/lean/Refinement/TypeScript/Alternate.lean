import Refinement.TypeScript.LineDecision
import Refinement.TypeScript.PrepFire

namespace OpenASL.Compare
open Lean Play SL1

structure Alternate where
  counters : List Item
  pixel : Json
  shots : List Shot
  deriving FromJson

def Alternate.check (trial : Alternate) (board : Boards.Board01.SightBoard) : Except String (List String) := do
  let items ← identify trial.counters
  let placed ← place items
  unless placed == Deployment.atG6 && (← identifyUnit items SightLine.defender) == ⟨3⟩ do
    throw "Expected the alternate G6 setup"
  unless SightLine.evidence board do throw "The J2, G6 or H5 evidence changed"
  let some opening := afterRally (AttackId := Nat) {} [1] (Card.opening .squadLeaderFourth board)
      placed (fireBoard board Card.playable) Card.data [] | throw "Illegal Rally in the alternate opening"
  let mut errors := []
  for shot in trial.shots do
    if let .error message := shot.check opening items then
      errors := (shot.summary items ++ " " ++ message) :: errors
  return errors

def Alternate.witnesses (trial : Alternate) (errors : List String) : Except String Unit := do
  unless trial.pixel == Json.mkObj [("clear",true),("crossed",Json.arr #[])] &&
      trial.shots.length == 3 && errors.length == 3 &&
      errors.all (·.endsWith "LOS, Lean blocked, OpenASL clear") do
    throw "Expected three clear shots through H5 on the OpenASL map"
  let items ← identify trial.counters
  for (m,shot) in [SightLine.Method.together,.directed,.gun].zip trial.shots do
    let plan ← shot.plan items
    let modifier : Int := if m == .directed then 2 else 3
    unless plan.toAttack == m.plan.toAttack && plan.direction.directors == m.plan.direction.directors &&
        shot.label == (if m == .gun then "J2 MMG" else "offered") &&
        shot.target == SightLine.site && shot.units == m.units && shot.sw == [Fire.gun] &&
        shot.directors == m.directors && !shot.blocked && shot.lostSight.isEmpty &&
        shot.eighths == some (8 * m.fp.toNat) && shot.column == some m.fp.toNat && shot.drm == some modifier &&
        shot.dice == [2,6] && shot.checks.isEmpty &&
        shot.marked.isPerm (shot.units ++ shot.sw ++ shot.directors) do
      throw s!"Unexpected J2 shot {shot.summary items}"
    let [r] := shot.results | throw "Expected one IFT result in G6"
    unless r.unit == SightLine.defender && r.kind == "none" && r.n.isNone && r.finalDr == 8 + modifier do
      throw "Unexpected G6 result"

end OpenASL.Compare
