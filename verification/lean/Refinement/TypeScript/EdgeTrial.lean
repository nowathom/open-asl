import Refinement.TypeScript.EdgeFire
import Refinement.TypeScript.Occupation
import Refinement.TypeScript.PrepFire

namespace OpenASL.Compare
open Lean Play SL1

structure EdgeAttack where
  target : String
  fp : Nat
  column : Nat
  drm : Int
  secondary : Bool
  deriving FromJson, DecidableEq

structure EdgeTrial where
  moves : List Walk
  ended : List Moment
  gun : String
  attacks : List EdgeAttack
  results : List UnitResult
  rolls : List (List Nat)
  next : String
  deriving FromJson

private def prepareEdge (trial : EdgeTrial) (board : Boards.Board01.SightBoard) (items : Counters)
    (placed : Setup.Log Turn.PlayerTurn) : Except String Start := do
  let clock := (List.range 17).map Turn.opening.after
  unless trial.ended == clock.map moment && trial.moves.map (·.unit) ==
      [EdgeFire.near,EdgeFire.across,EdgeFire.distant] &&
      trial.moves.all (·.origin == "1K5") &&
      trial.moves.map (·.steps) == [["1K4","1J3"],["1K4","1K3"],["1K4"]] do
    throw "Unexpected lead-up to the J2–K4 shot"
  let first := journal placed [] []
  let ge := journal placed [] (← Walk.phase board items 1 .second trial.moves)
  let some mid := Card.replay [(.first,{}),(.second,{})] board first [ge.turn]
    | throw "Illegal opening turns for the J2–K4 shot"
  for (label,id,h) in [(EdgeFire.near,9,EdgeFire.hex false),(EdgeFire.across,8,EdgeFire.hex true),
      (EdgeFire.distant,7,EdgeFire.k4),(Fire.carrier,34,EdgeFire.j2),(trial.gun,35,EdgeFire.j2)] do
    unless (← identifyUnit items label) == ⟨id⟩ && mid.state.field.position ⟨id⟩ == some h &&
        mid.state.field.condition ⟨id⟩ == .good do throw s!"Unexpected unit {label}"
  let some after := PlayerTurn.nextRally {} board Card.playable Card.data
      (Card.leaderPortage .squadLeaderFourth) mid.state [] | throw "Illegal second Soviet Rally"
  return after

/-- §17.5 allows an earlier first target. By Lane.declared_iff every
    explicit first target must contain an enemy. Try every such hex. -/
private def checkEdgeChoices (s : Start) (roll : Dice.Pair) : Except String Unit := do
  let d := s.fire.movement
  let possible := (d.roster.counters.filterMap fun c =>
    if c.profile.owner == .second && c.profile.kind.isInfantry then d.position c.id else none).eraseDups
  let events : List (InfantryMorale.Event Nat) := [.fire (.declare .first 1),.fire (.resolve ⟨1,roll⟩)]
  for left in [false,true] do
    let adjacent := EdgeFire.hex left
    unless possible.contains adjacent && possible.contains EdgeFire.k4 do throw "Missing German target"
    for first in none :: possible.map some do
      let plan := EdgeFire.plan left first
      let record := InfantryMorale.prep {} s.fire s.counters (fun _ => plan) s.past events
      let engage := first == some adjacent
      if first.isSome && !engage && first != some EdgeFire.k4 then
        unless record.isNone do throw "Lean accepted a target off the declared ray"
        continue
      let some result := record | throw "Lean rejected the selected edge or first target"
      let [(_,main)] := result.fire.reports | throw "Missing K4 report"
      unless main.target == EdgeFire.k4 && main.roll == roll && main.effect == .result .noEffect do
        throw "Unexpected main target or result"
      if engage then
        let [extra] := result.trace.extra | throw "Expected a single secondary attack"
        let factors := (InfantryFire.sourcePower s.fire (Movement.initial d)
          {plan with target := adjacent} EdgeFire.j2 EdgeFire.gun).map Prod.fst
        unless extra.target == adjacent && extra.roll == roll && extra.stationary == .result (.morale 0) &&
            factors.any (fun p => p.numerator == 8 * p.denominator) &&
            result.morale.pending.map (·.subject) == [EdgeFire.victim left] do
          throw "Unexpected secondary FP, target, roll or morale obligation"
      else
        unless result.trace.extra.isEmpty && result.morale.pending.isEmpty do
          throw "An earlier unit was attacked despite starting at K4"

def EdgeTrial.check (trial : EdgeTrial) (board : Boards.Board01.SightBoard) (items : Counters)
    (placed : Setup.Log Turn.PlayerTurn) : Except String Unit := do
  let s ← prepareEdge trial board items placed
  let some values := trial.rolls.head? | throw "Missing K4 roll"
  let roll ← pair values
  unless roll == EdgeFire.roll && trial.gun == Fire.gun do throw "Changed K4 attack"
  checkEdgeChoices s roll

def EdgeTrial.discrepancies (trial : EdgeTrial) : List String := Id.run do
  let primary := trial.attacks.filter (!·.secondary)
  let secondary := trial.attacks.filter (·.secondary)
  unless primary == [⟨"1K4",4,4,3,false⟩] do return ["Changed main shot at K4"]
  if secondary.isEmpty then return []
  let [attack] := secondary | return ["Both sides of the K4 ray engaged"]
  let some unit := EdgeFire.occupant attack.target | return [s!"Off the K4 ray at {attack.target}"]
  unless ["1J3","1K3"].contains attack.target do return ["Repeated primary target"]
  unless attack.fp == 8 && attack.column == 8 && attack.drm == 0 &&
      trial.results.any (fun r => r.unit == unit && r.kind == "NMC" && r.finalDr == 8) &&
      (trial.rolls.length > 1 || trial.next != "phase") do
    return [s!"1J2→1K4 via {attack.target}, OpenASL {attack.fp} FP vs Lean 8 FP and a morale check"]
  return []

def EdgeTrial.witness (trial : EdgeTrial) : Bool :=
  trial.attacks == [⟨"1K4",4,4,3,false⟩,⟨"1J3",4,4,0,true⟩] &&
    trial.results.map (fun r => (r.unit,r.kind,r.finalDr)) ==
      [(EdgeFire.distant,"none",11),(EdgeFire.near,"none",8)] &&
    trial.rolls == [[2,6]] && trial.next == "phase"

end OpenASL.Compare
