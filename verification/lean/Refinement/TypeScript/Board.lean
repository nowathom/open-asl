import Refinement.TypeScript.Geometry
import Rules.RuleTables
import Lean.Data.Json
import Scenarios.SL1Board

namespace OpenASL.Compare
open Lean Play SL1 Boards.Board01

structure Edge where
  to : String
  road : Bool
  ticks : Nat
  deriving FromJson

structure CellObservation where
  name : String
  q : Int
  r : Int
  s : Int
  terrain : String
  neighbors : List Edge
  ranges : List Nat
  sight : String
  deriving FromJson

structure BoardReport where
  edges : Nat := 0
  roads : Nat := 0
  correctRange : Nat := 0
  clear : Nat := 0
  agree : Nat := 0
  near : Nat := 0
  terrain : List String := []
  links : List String := []
  costs : List String := []
  extra : List String := []
  missing : List String := []
  borderline : List String := []
  deriving Repr

private def surface (c : Site) : String :=
  if c.terrain == .stoneBuilding then "building-stone"
  else if c.terrain == .woodenBuilding then "building-wood"
  else if c.terrain == .woods then "woods"
  else if c.terrain == .road || c.terrain == .openGround then "open"
  else "other"

def mf (ticks : Nat) : String :=
  if ticks % 2 == 0 then s!"{ticks / 2}"
  else if ticks == 1 then "½" else s!"{ticks / 2}½"

def compareBoard (cells : List CellObservation) (board : SightBoard) : Except String BoardReport := do
  let addresses := Card.grid.entries
  unless cells.map (·.name) == addresses.map (fun p => "1" ++ Card.name p.1) do
    throw "The locations or their order differ from the SL1 address table"
  let scene := board.scene Card.playable
  let mut report : BoardReport := {}
  for (row,(index,h)) in cells.zip addresses do
    let some origin := board.sheet.byName[Card.name index]? | throw s!"Missing {row.name}"
    unless h == origin.hex && row.q == h.q && row.r == h.r && row.s == -h.q - h.r do
      throw s!"Different cube coordinates at {row.name}"
    unless row.terrain == surface origin do
      report := {report with terrain := s!"{row.name} {row.terrain}/{surface origin}" :: report.terrain}
    let adjacent := addresses.filter (fun p => h.distance p.2 == 1)
    unless (row.neighbors.map Edge.to).isPerm (adjacent.map (fun p => "1" ++ Card.name p.1)) do
      throw s!"Different neighbors at {row.name}"
    for edge in row.neighbors do
      let some target := board.sheet.byName[edge.to.drop 1]? | throw s!"Missing {edge.to}"
      let tag := s!"{row.name}→{edge.to}"
      report := {report with edges := report.edges + 1, roads := report.roads + edge.road.toNat}
      unless board.sheet.roads[(origin.name,target.name)]? == some edge.road do
        report := {report with links := tag :: report.links}
      let some cost := board.sheet.movement.entryCostUsing
        RulesEdition.squadLeaderFourth.tables.infantryEntry h target.hex | throw s!"No cost at {tag}"
      unless cost.ticks == edge.ticks do
        report := {report with costs := s!"{tag} {mf edge.ticks} vs {mf cost.ticks} MF" :: report.costs}
    unless row.ranges.length == addresses.length && row.sight.length == addresses.length do
      throw s!"Incomplete sight or distance matrix at {row.name}"
    for ((to,z),(dist,value)) in addresses.zip (row.ranges.zip row.sight.toList) do
      let tag := s!"{row.name}→1{Card.name to}"
      unless h.distance z == dist do throw s!"Incorrect range at {tag}"
      unless ['.','?','#'].contains value do throw s!"Unknown LOS value at {tag}"
      let some clear := Sight.levelLOS Footprint.hit scene.marks board.buildings scene.features
        ⟨h,.ground⟩ ⟨z,.ground⟩ | throw s!"No sight result at {tag}"
      let visible := value == '.'
      report := {report with
        correctRange := report.correctRange + 1, clear := report.clear + visible.toNat,
        near := report.near + (value == '?').toNat}
      if visible == clear then
        report := {report with agree := report.agree + 1}
      else if visible then
        report := {report with extra := tag :: report.extra}
      else if value == '?' then
        report := {report with borderline := tag :: report.borderline}
      else
        report := {report with missing := tag :: report.missing}
  return report

def BoardReport.groups (r : BoardReport) : List (String × List String) :=
  [("Terrain",r.terrain),("Road",r.links),("Entry cost",r.costs),("Extra clear LOS",r.extra),
   ("Missing clear LOS",r.missing),("Missing clear LOS flagged near",r.borderline)]

def BoardReport.witnesses (r : BoardReport) : Bool :=
  let roads := ["1A5→1B5","1A6→1B5","1B5→1A6","1B5→1A5"]
  let reversed := fun (s : String) => String.intercalate "→" (s.splitOn "→").reverse
  r.edges == 904 && r.roads == 142 && r.correctRange == 28224 && r.clear == 5148 &&
    r.agree == 28094 && r.near == 1174 && r.terrain.isEmpty && r.links.isPerm roads &&
    r.costs.isPerm (roads.map (· ++ " ½ vs 1 MF")) && r.extra.length == 114 &&
    r.extra.contains "1J2→1G6" && r.missing.isPerm ["1M5→1N2","1N2→1M5"] &&
    r.borderline.length == 14 && [r.extra,r.missing,r.borderline].all (fun lines =>
      lines.all (fun s => lines.contains (reversed s) && reversed s != s))

end OpenASL.Compare
