import Refinement.TypeScript.Translation

namespace OpenASL.Compare
open Lean Play SL1

structure Moment where
  turn : Nat
  attacker : String
  phase : String
  owner : Option String
  deriving FromJson, DecidableEq, Repr

structure QuietGame where
  decisions : List Moment
  ended : List Moment
  winners : List (Option String)
  deriving FromJson

def journal (placed : Setup.Log Turn.PlayerTurn)
    (rally : List RallyPhase.Event) (movement : List (TurnHistory.Event Nat Play.Movement.Step))
    (advance : List (TurnHistory.Event Nat Play.Movement.Step) := [])
    (combat : List CloseCombat.Event := [.seal]) : PlayerTurn.Journal Nat :=
  let empty : Opening.Ordinary Nat := ⟨fun _ => ⟨⟨⟨0,0⟩,[]⟩,[],fun _ => .ground,.ground,{},fun _ => {}⟩,[]⟩
  ⟨placed, rally, empty, .basic (movement ++ [.finish .movement]) ⟨fun i => ⟨empty.plans i,[]⟩,[]⟩, empty,
    {rout := [], advance := advance ++ [.finish .advance], combat}⟩

def replayTurn (board : Boards.Board01.SightBoard) (placed : Setup.Log Turn.PlayerTurn)
    (rally : List RallyPhase.Event) (movement : List (TurnHistory.Event Nat Play.Movement.Step))
    (additional : Nat := 0)
    (advance : List (TurnHistory.Event Nat Play.Movement.Step) := [])
    (combat : List CloseCombat.Event := [.seal]) : Option (Card.Result Nat) :=
  let first := journal placed rally movement advance combat
  Card.replay [(.first,{}),(.second,{})] board first (List.replicate additional first.turn)

def side : Turn.PlayerTurn → String
  | .first => "ru"
  | .second => "ge"

private def phase : Turn.Phase → String
  | .rally => "RPh"
  | .prepFire => "PFPh"
  | .movement => "MPh"
  | .defensiveFire => "DFPh"
  | .advancingFire => "AFPh"
  | .rout => "RtPh"
  | .advance => "APh"
  | .closeCombat => "CCPh"

def moment (c : Turn.Cursor) : Moment :=
  ⟨c.gameTurn,side c.playerTurn,phase c.phase,none⟩

/-- This is the fork's schedule for pass commands when nothing routes
    or fights. Rally has two independent passes. Lean allows either order. -/
private def passes (c : Turn.Cursor) : List Moment :=
  let p := fun player => {(moment c) with owner := some (side player)}
  match c.phase with
  | .rally => [p c.playerTurn,p c.playerTurn.other]
  | .defensiveFire => [p c.playerTurn.other]
  | .rout | .closeCombat => []
  | _ => [p c.playerTurn]

def QuietGame.check (game : QuietGame) (board : Boards.Board01.SightBoard)
    (placed : Setup.Log Turn.PlayerTurn) : Except String Unit := do
  let clocks := (List.range (Card.playerTurns * 8)).map Turn.opening.after
  unless game.ended == clocks.map moment do throw "Unexpected phase end in quiet play"
  unless game.decisions == clocks.flatMap passes do throw "The quiet pass schedule changed"
  unless game.winners.length == Card.playerTurns do throw "Wrong number of player turns"
  for (winner,n) in game.winners.zipIdx do
    let some out := replayTurn board placed [] [] n | throw s!"Quiet turn {n+1} rejected"
    let ends := clocks.take ((n+1)*8)
    unless out.state.history == ends.map (fun c => .finish c.phase) &&
        (TurnHistory.replay out.state.history).cursor == Turn.opening.after ((n+1)*8) do
      throw s!"Different history at phase boundary {n+1}"
    unless winner == out.winner.map side && Card.unbrokenSquads out.state .first == 21 &&
        Card.unbrokenSquads out.state .second == 13 && Card.taken out.state .first == 0 &&
        Card.taken out.state .second == 0 && placed.all (fun p =>
          out.state.field.position p.counterId == some p.destination &&
          out.state.weapon p.counterId == Card.data.weapon p.counterId) do
      throw s!"Quiet result differs after player turn {n+1}"

end OpenASL.Compare
