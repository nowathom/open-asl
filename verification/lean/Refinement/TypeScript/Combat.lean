import Refinement.TypeScript.ContestDecision
import Refinement.TypeScript.PrepFire

namespace OpenASL.Compare
open Lean Play SL1

structure JointAttempt where
  first : String
  second : String
  error : Option String
  deriving FromJson

structure CombatRoll where
  hex : String
  side : String
  attacker : String
  target : String
  power : Nat
  defense : Nat
  odds : String
  drm : Int
  kill : Nat
  result : String
  dice : List Nat
  deriving FromJson

structure Combat where
  origin : String
  via : String
  hex : String
  mover : String
  squads : List String
  leader : String
  guns : List String
  declined : Bool
  offered : Nat
  attempts : List JointAttempt
  rolls : List CombatRoll
  losses : List String
  deriving FromJson

private def CombatRoll.check (r : CombatRoll) (counters : Counters) (a : CloseCombat.Attack) :
    Except String Dice.Pair := do
  let roll ← pair r.dice
  let side := if a.side == .first then "ru" else "ge"
  let odds : Odds := ⟨r.power,r.defense,r.odds,r.kill⟩
  let table := CloseCombat.fourthEdition
  let some lost := a.losses table Contest.field roll | throw "Cannot resolve the observed attack"
  unless (← site r.hex) == a.site && r.side == side && a.attackers == [← identifyUnit counters r.attacker] &&
      a.targets == [← identifyUnit counters r.target] && r.drm == 0 &&
      a.powers Contest.field == some (r.power,r.defense) && odds.agrees &&
      r.result == (if lost.isEmpty then "no effect" else "eliminated") do
    throw s!"Close Combat disagreement for {r.attacker} against {r.target}"
  return roll

private def Combat.checkField (c : Combat) (items : Counters) : Except String Unit := do
  let guard ← identifyUnit items c.mover
  let step : Play.Movement.Step := ⟨[guard],← site c.origin,← site c.via,[]⟩
  let enter : Play.Movement.Step := ⟨[guard],step.destination,← site c.hex,[]⟩
  let germans ← (c.leader :: c.squads ++ c.guns).mapM (identifyUnit items)
  unless c.mover == Contest.guardId && step == Contest.move && enter == Contest.enter &&
      c.squads == [Contest.left,Contest.right,Contest.third] && c.leader == Contest.leader &&
      c.guns == [Contest.left ++ ".sw1",Contest.right ++ ".sw1"] &&
      germans.map CounterId.serial == [0,1,2,3,4,5] do throw "Different combatants at F5"
  let pairs := c.squads.flatMap fun a => (c.squads.erase a).map (fun b => (a,b))
  unless c.attempts.map (fun x => (x.first,x.second)) == pairs do
    throw "Missing or duplicate German declarations"

def Combat.missing (c : Combat) : Nat :=
  let refused := c.attempts.filter (·.error.isSome)
  (([.firstTwo,.outside,.lastTwo] : List Contest.Pairing).countP fun p =>
    let (a,b) := p.firers
    refused.any (fun x => x.first == a.2 && x.second == b.2) &&
    refused.any (fun x => x.first == b.2 && x.second == a.2))

def Combat.check (c : Combat) (board : Boards.Board01.SightBoard) (placed : Setup.Log Turn.PlayerTurn)
    (items : Counters) : Except String Unit := do
  c.checkField items
  let replay := fun journal => replayTurn board placed []
    [.enter .first Contest.move,.release .first] 0 [.advanceUnit .first Contest.enter] journal
  if (replay [.seal]).isSome then throw "Lean accepted no attacks at a contested F5"
  unless c.rolls.length == Contest.duel.length do throw "Missing or extra Close Combat rolls"
  let pairs ← (c.rolls.zip Contest.duel).mapM fun (r,a) => r.check items a
  let journal := Contest.duel.map CloseCombat.Event.designate ++ .seal :: pairs.map CloseCombat.Event.roll
  let some out := replay journal | throw "Lean rejected the reciprocal F5 attacks"
  let losses ← c.losses.mapM (identifyUnit items)
  unless losses.Nodup && items.all (fun (id,_) =>
      out.state.field.position id == (if losses.contains id then none else Contest.position id) &&
      out.state.weapon id == Card.data.weapon id) do
    throw "Position after the duel disagrees"

end OpenASL.Compare
