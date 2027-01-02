import Lean.Data.Json
import Rules.Section10FireResolution
import Rules.CloseCombatTable

namespace OpenASL.Compare
open Lean Play

structure Cell where
  column : Nat
  score : Int
  kind : String
  n : Option Nat
  deriving FromJson

structure Odds where
  attack : Nat
  defense : Nat
  label : String
  kill : Nat
  deriving FromJson

structure Charts where
  cells : List Cell
  columns : List (Option Nat)
  odds : List Odds
  deriving FromJson

def Cell.result (c : Cell) : Option Morale.Result :=
  match c.kind,c.n with
  | "KIA",none => some .kia
  | "none",none => some .noEffect
  | "NMC",none => some (.morale 0)
  | "MC",some (n+1) => some (.morale (n+1))
  | _,_ => none

def Odds.agrees (o : Odds) : Bool :=
  let row := CloseCombat.fourthEdition.column o.attack o.defense
  let label := match row with
    | some r => if r.defender == 5 then "<1:4" else s!"{r.attacker}:{r.defender}"
    | none => "<1:4"
  o.label == label &&
    o.kill == (row.map CloseCombat.OddsRow.killNumber).getD CloseCombat.fourthEdition.belowFirstThreshold

def Charts.check (samples : Charts) : Except String Unit := do
  let table := FireResolution.fourthEdition
  let expected := table.columns.flatMap fun c => (List.range 23).map fun (i : Nat) => (c,(i : Int) - 3)
  unless samples.cells.map (fun c => (c.column,c.score)) == expected do
    throw "IFT headings or score range changed"
  for c in samples.cells do
    unless c.result.isSome && c.result == table.entry c.column c.score do
      throw s!"IFT disagreement at {c.column} FP and modified roll {c.score}"
  unless samples.columns.length == 321 do throw "Missing firepower samples"
  for (col,eighths) in samples.columns.zipIdx do
    unless col == FireResolution.column table.columns ⟨eighths,3⟩ do
      throw s!"IFT column disagreement at {eighths}/8 FP"
  let expectedOdds := (List.range 36).flatMap fun a => (List.range 36).map fun b => (a+1,b+1)
  unless samples.odds.map (fun o => (o.attack,o.defense)) == expectedOdds do
    throw "Missing Close Combat samples"
  for o in samples.odds do
    unless o.agrees do
      throw s!"Close Combat disagreement at {o.attack} against {o.defense}"

end OpenASL.Compare
