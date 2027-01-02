import Refinement.TypeScript.Charts
import Refinement.TypeScript.Translation

namespace OpenASL.Compare
open Lean Play SL1

structure UnitResult where
  unit : String
  kind : String
  n : Option Nat
  finalDr : Int
  deriving FromJson

structure TestRoll where
  unit : String
  dice : List Nat
  outcome : String
  led : Bool
  deriving FromJson

structure Shot where
  label : String
  lostSight : List String
  units : List String
  sw : List String
  directors : List String
  target : String
  dice : List Nat
  blocked : Bool
  marked : List String
  eighths : Option Nat
  column : Option Nat
  drm : Option Int
  results : List UnitResult
  checks : List TestRoll
  deriving FromJson

def pair (values : List Nat) : Except String Dice.Pair := do
  let [a,b] := values | throw "Expected two dice"
  let some dice := Dice.Pair.ofFaces? a b | throw "Out-of-range die face"
  return dice

def Shot.plan (items : Counters) (shot : Shot) : Except String InfantryFire.Plan := do
  let inherent ← shot.units.mapM (identifyUnit items)
  let weapons ← shot.sw.mapM fun w => do
    let some (_,item) := items.find? (fun p => p.2.id == w) | throw s!"Absent weapon {w}"
    let some carrier := item.carrier | throw s!"Unassigned weapon {w}"
    return FireDeclaration.Source.support (← identifyUnit items carrier) (← identifyUnit items w)
  return {
    target := ← site shot.target
    sources := inherent.map FireDeclaration.Source.inherent ++ weapons
    originFloor := fun _ => .ground
    targetFloor := .ground
    direction := {directors := ← shot.directors.mapM (identifyUnit items)} }

private def same (a b : List String) : Bool :=
  a.mergeSort == b.mergeSort

def Shot.summary (shot : Shot) (items : Counters) : String :=
  let participants := (shot.units ++ shot.sw ++ shot.directors).filterMap fun id =>
    items.find? fun p => p.2.id == id
  let origins := (participants.map (·.2.hex)).eraseDups
  s!"{shot.label} {String.intercalate "+" origins}→{shot.target} {participants.map (·.1.serial)}"

abbrev Start := AfterRally Boards.Board01.Footprint Nat

private def checkEffect (start : Start) (items : Counters) (shot : Shot) (plan : InfantryFire.Plan)
    (report : InfantryFire.Report Morale.Result) : Except String Unit := do
  let blocked := report.effect == .blocked
  if blocked != shot.blocked then
    throw s!"LOS, Lean {(if blocked then "blocked" else "clear")}, OpenASL {(if shot.blocked then "blocked" else "clear")}"
  unless same shot.marked (shot.units ++ shot.sw ++ shot.directors) do throw "Prep fire markers"
  let moved := Movement.initial start.fire.movement
  let some parts := plan.sources.mapM
      (InfantryFire.sourceContribution start.fire moved plan start.fire.previousRulings)
    | throw "No firepower decomposition"
  let missed ← shot.lostSight.mapM (identifyUnit items)
  let sources := (plan.sources.zip parts).filterMap fun (src,part) =>
    if part.clear then none else some src.firingCounter
  unless (missed.map CounterId.serial).mergeSort == (sources.map CounterId.serial).mergeSort do
    throw "Per-source sight"
  if blocked then
    unless shot.results.isEmpty do throw "Effects on a blocked shot"
    return
  let power := Firepower.total ((parts.filter (·.clear)).map (·.factors))
  unless shot.eighths.any (fun n => n * power.denominator == 8 * power.numerator) do
    throw s!"Firepower, Lean {power.numerator}/{power.denominator}, OpenASL {shot.eighths}/8"
  unless shot.column == FireResolution.column FireResolution.fourthEdition.columns power do throw "IFT column"
  let some terrain := start.fire.board.protection .squadLeaderFourth ⟨plan.target,plan.targetFloor⟩ parts
    | throw "No terrain reading"
  let drm := plan.direction.modifier (FireDirection.rating start.fire.face) + terrain.modifier
  unless shot.drm == some drm do throw s!"Modifier, Lean {drm}, OpenASL {shot.drm}"
  let targets := items.filter fun (_,p) => p.hex == shot.target && p.kind != "sw"
  unless same (targets.map (·.2.id)) (shot.results.map (·.unit)) do throw "Affected infantry"
  for r in shot.results do
    let value : Cell := ⟨shot.column.getD 0,r.finalDr,r.kind,r.n⟩
    unless r.finalDr == report.roll.sum + drm && value.result.map InfantryFire.Effect.result == some report.effect do
      throw s!"IFT result for {r.unit}"

def Shot.check (start : Start) (items : Counters) (shot : Shot) : Except String Unit := do
  let plan ← shot.plan items
  let roll ← pair shot.dice
  let mut events : List (InfantryMorale.Event Nat) :=
    [.fire (.declare .first 1),.fire (.resolve ⟨1,roll⟩)]
  let run := InfantryMorale.prep {} start.fire start.counters (fun _ => plan) start.past
  if (run [.fire (.declare .first 1)]).isNone then
    throw s!"Illegal declaration, OpenASL used {shot.eighths.getD 0 / 8} FP"
  let some current := run events | throw "Illegal resolution"
  let [(_,report)] := current.fire.reports | throw "Unexpected number of primary reports"
  checkEffect start items shot plan report
  let mut record := current
  for test in shot.checks do
    let id ← identifyUnit items test.unit
    let some duty := record.morale.pending.find? (fun d => d.subject == id) | throw "Unexpected morale roll"
    let leader := items.find? fun (_,p) => p.hex == shot.target && p.kind == "leader" && p.id != test.unit
    let help := if test.led then leader.map Prod.fst else none
    if test.led && help.isNone then throw "Missing leader"
    events := events ++ [.check ⟨duty,help,← pair test.dice⟩]
    let some next := run events | throw s!"Morale check rejected for {test.unit}"
    record := next
    let result := match next.morale.condition id with
      | .good => "passed" | .broken => "broken" | .eliminated => "eliminated" | .berserk => "berserk"
    unless test.outcome == result do throw s!"{test.unit}, Lean {result}, OpenASL {test.outcome}"
  unless record.morale.pending.isEmpty do throw "Checks still pending"

end OpenASL.Compare
