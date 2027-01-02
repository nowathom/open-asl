import Lean.Data.Json
import Scenarios.SL1Victory

namespace OpenASL.Compare
open Lean Play SL1

structure Item where
  id : String
  side : String
  sites : List String
  hex : String
  carrier : Option String
  definition : String
  kind : String
  nation : String
  fp : Option Nat
  range : Option Nat
  morale : Option Nat
  brokenMorale : Option Nat
  leadership : Option Int
  breakdown : Option Nat
  portage : Option Nat
  repair : Option Nat
  removeOnSix : Option Bool
  deriving FromJson

structure Entry where
  units : List String
  origin : String
  target : String
  ticks : Nat
  released : Bool
  stopped : Bool
  finished : Bool
  selected : Bool
  listed : Bool
  error : Option String
  deriving FromJson

def site (label : String) : Except String Hex :=
  match Card.grid.entries.find? (fun p => "1" ++ Card.name p.1 == label) with
  | none => .error s!"Outside SL1: {label}"
  | some p => .ok p.2

private def matchesPiece (c : Item) (p : Card.Spec) : Bool :=
  let nation := if p.home.defender == .first then "ru" else "ge"
  let rating := fun (f : PrintedFire) => c.fp == some f.firepower && c.range == some f.normalRange
  let morale := fun (n : Nat) => c.morale == some n && c.brokenMorale == some n
  c.side == nation && c.nation == nation && c.sites.isPerm (p.home.names.map ("1" ++ ·)) &&
    match p.piece.face false with
    | .leader l => c.kind == "leader" && morale l.morale && c.leadership == some l.leadership
    | .squad s => c.kind == "squad" && morale s.morale && rating s.fire
    | .machineGun g => c.kind == "sw" && c.definition == nation ++ "." ++ g.designation && rating g.fire &&
        c.breakdown == some g.breakdown && c.repair == some 1 && c.removeOnSix == some true &&
        (p.piece.model.bind RulesEdition.squadLeaderFourth.tables.portage).map (·.squad) == c.portage

abbrev Counters := List (CounterId × Item)

/-- Match by country, entire starting area and printed ratings. Use stable
    occurrence order only to break ties among otherwise identical pieces. -/
def identify (items : List Item) : Except String Counters := do
  unless (items.map Item.id).Nodup do throw "Repeated OpenASL counter ID"
  let mut remaining := items
  let mut matched := []
  for (p,n) in Card.inventory.zipIdx do
    let some i := remaining.findIdx? (fun c => matchesPiece c p)
      | throw s!"No matching counter for card ID {n} ({repr p})"
    let some c := remaining[i]? | throw "Missing counter"
    matched := (CounterId.mk n,c) :: matched
    remaining := remaining.eraseIdx i
  unless remaining.isEmpty do throw "Unexpected additional OpenASL counters"
  return matched.reverse

def place (counters : Counters) : Except String (Setup.Log Turn.PlayerTurn) :=
  counters.mapM fun (id,c) => do
    let side := if c.side == "ru" then Turn.PlayerTurn.first else .second
    return .place side id (← site c.hex)

def prepare (board : Boards.Board01.SightBoard) (placed : Setup.Log Turn.PlayerTurn) :
    Option (DefensiveFire.AfterPrep Boards.Board01.Footprint Nat) := do
  let start ← afterRally {} [1] (Card.opening .squadLeaderFourth board) placed
    (fireBoard board Card.playable) Card.data []
  let unused := fun _ => InfantryFire.Plan.mk ⟨⟨0,0⟩,[]⟩ [] (fun _ => .ground) .ground {} (fun _ => {})
  DefensiveFire.afterPrep {} start.fire start.counters (movementBoard board Card.playable) start.past unused []

def identifyUnit (items : Counters) (name : String) : Except String CounterId := do
  let some item := items.find? (fun p => p.2.id == name) | throw s!"Unmatched ID {name}"
  return item.1

def translateStep (counters : Counters) (units : List String) (origin target : String) :
    Except String Play.Movement.Step := do
  let movers ← units.mapM (identifyUnit counters)
  let mut loads := []
  for (weapon,c) in counters do
    if let some carrier := c.carrier then
      if carrier ∈ units then
        loads := Play.Movement.Load.mk weapon (← identifyUnit counters carrier) :: loads
  return ⟨movers,← site origin,← site target,loads.reverse⟩

def translate (counters : Counters) (move : Entry) : Except String Play.Movement.Step :=
  translateStep counters move.units move.origin move.target

end OpenASL.Compare
