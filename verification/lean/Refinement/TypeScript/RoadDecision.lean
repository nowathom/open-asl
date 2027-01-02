import Refinement.TypeScript.MoveStep
import Refinement.TypeScript.Road

namespace OpenASL.Road
open TypeScript Play SL1

def unit := "ru.9.0.ru.628.10"

def Exit.name : Exit → String
  | .a5 => "1A5"
  | .a6 => "1A6"

structure Entry where
  route : MoveStep.Route
  decision : String

def walk (x : Exit) : List Entry :=
  [⟨⟨"1E4","1D4",["1E3","1F3","1F4","1E5","1D4","1D3"],"building-wood",2,[unit],"d139"⟩,"d132"⟩,
   ⟨⟨"1D4","1C5",["1D3","1E4","1E5","1D5","1C5","1C4"],"open",1,[unit],"d146"⟩,"d139"⟩,
   ⟨⟨"1C5","1B5",["1C4","1D4","1D5","1C6","1B5","1B4"],"open",1,[unit],"d153"⟩,"d146"⟩,
   ⟨⟨"1B5",x.name,["1B4","1C5","1C6","1B6","1A6","1A5"],"open",1,[unit],"d160"⟩,"d153"⟩]

def first : Value := .object [
  ("units",.array [.str unit]),("hex",.str "1E4"),("off",.null),
  ("allowance",.object [(unit,.num 4)]),("spent",.object [(unit,.num 0)]),
  ("assault",.bool false),("hexesEntered",.num 0),("roadOnly",.bool false)]

def canon := typescript% "packages/rules/src/common/map.ts" "method:HexGridMap:canon"
def pairKey := typescript% "packages/rules/src/common/map.ts" "method:HexGridMap:pairKey"
def roadHexside := typescript% "packages/rules/src/common/map.ts" "method:HexGridMap:roadHexside"

def keys (connected : Bool) :=
  ["1B5|1C5"] ++ if connected then ["1A5|1B5","1A6|1B5"] else []

def road (connected : Bool) (a b : String) : Option Value := do
  let vm := machine closed 32
  let alias := Value.object [("alias",.dict [])]
  let map := Value.object [("roads",.set (keys connected)),("pairKey",← vm.eval [] pairKey),
    ("canon",← vm.eval [("this",alias)] canon)]
  vm.run [("this",map)] roadHexside [.str a,.str b]

def scope : Option Scope := do
  (machine closed 64).bindings (← MoveStep.scope)
    (typescriptBindings% "packages/rules/src/sk1/movement.ts" ["MOVE_ENTER","trailEntry"])

def reads (connected : Bool) (r : MoveStep.Route) (entered : Bool) : Host
  | "hex",[.str dst] => do
    guard (dst == r.toSite)
    let features := if dst == "1D4" then [] else [Value.str "road:paved"]
    return .object [("terrain",.str r.terrain),("features",.array features)]
  | "roadHexside",[.str src,.str dst] => do
    guard (src == r.fromSite && dst == r.toSite)
    road connected src dst
  | "proc",[.str "sk1.move.enter"] => some (.external "capture")
  | "capture",[_,ms,to,cost,.bool false,.undefined] => some (.array [ms,to,cost])
  | "fromEntries",[.array [.array [.str id,value]]] => some (.object [(id,value)])
  | name,args => MoveStep.observations r entered name args

def env (r : MoveStep.Route) (ms : Value) (entered : Bool) : Value :=
  let loc := if entered then r.toSite else r.fromSite
  match MoveStart.position loc r.units [("sk1.move",ms)] [
    ("map",.object (MoveStep.externals ["hex","offboardHex","neighbors","roadHexside"])),
    ("terrain",.object [(r.terrain,.object [("mf",.num r.cost)])])] with
  | .object fields => .object (("proc",.external "proc") :: fields)
  | _ => .undefined

def empty := ["loc.adjacent","hex.inPlay","stack.limit","move.roadBonusStep",
    "move.minimumMoveAllowed","move.trailPoint"]

def command (e : Entry) (entered : Bool) : Scope :=
  if entered then [("type",.str "move.end")]
  else [("type",.str "move.step"),("to",.str e.route.toSite)]

def invoke (connected : Bool) (e : Entry) (ms : Value) (entered : Bool) :
    Option Engine.Invocation := do
  let r := e.route
  Engine.invocation (reads connected r entered) (← scope) (env r ms entered)
    MoveStep.callbacks empty (if entered then MoveStep.finish else MoveStep.step)
    {id := if entered then r.endId else e.decision} (command e entered)

def validate (connected : Bool) (e : Entry) (ms : Value) (entered : Bool) :=
  (invoke connected e ms entered).bind Engine.Invocation.validate

def resolve := typescript% "packages/rules/src/sk1/movement.ts" "resolveStep"
def roadSide := typescript% "packages/rules/src/sk1/movement.ts" "local:enterHex:roadSide"
def viaRoad := typescript% "packages/rules/src/sk1/movement.ts" "local:enterHex:viaRoad"
def bonusStep := typescript% "packages/rules/src/sk1/movement.ts" "local:enterHex:bonusStep"
def nextState := typescript% "packages/rules/src/sk1/movement.ts" "local:enterHex:next"

/-- Observe the arguments to the last procedure call. An earlier return
    (including an offboard exit) cannot produce a captured entry. -/
private def toEntry : Option Tree := do
  let .node .lambda _ [params,.node .block _ body] := resolve | none
  let .node .exec _ [call] :: rest := body.reverse | none
  return .node .lambda "" [params,.node .block "" (rest.reverse ++ [.node .ret "" [call]])]

/-- On the ground-level, non-Bypass path without stopped units, rest
    preserves the movement fields read below. No tags or other events
    beyond this movement record are represented. -/
def enter (connected : Bool) (e : Entry) (ms : Value) : Option Value := do
  let names ← scope
  let ctx := env e.route ms false
  let hooks := Query.sorted (← MoveStep.callbacks.mapM Query.hook)
  let vm := machine (Query.dispatch (reads connected e.route false) names ctx hooks empty 10) 80
  let .array [before,to,cost] ← vm.run names (← toEntry) [ctx,.object (command e false)] | none
  let base : Scope := [("ctx",ctx),("ms",before),("to",to),("toLoc",to),("cost",cost),
    ("woods",.bool false),("level",.num 0),("sub",.undefined),("extra",.undefined),("rest",before),
    ("Object",.object [("fromEntries",.external "fromEntries")])] ++ names
  let vars := ("roadSide",← vm.eval base roadSide) :: base
  vm.eval (("viaRoad",← vm.eval vars viaRoad) :: ("bonusStep",← vm.eval vars bonusStep) :: vars) nextState

def paid (ms : Value) : Option Value := do
  (← ms.get (.str "spent")).get (.str unit)

def advance (connected : Bool) (ms : Value) (e : Entry) : Option Value := do
  guard (MoveStart.allowed (validate connected e ms false))
  enter connected e ms

def via (connected : Bool) (x : Exit) (count : Nat) :=
  ((walk x).take count).foldlM (advance connected) first

def total (ms : Value) : Option MovementFactors := do
  match ← paid ms with
  | .num (.ofNat n) => return .whole n
  | .half (.ofNat n) => return .plusHalf n
  | _ => none

def receipt (connected : Bool) (x : Exit) : Option (List (String × MovementFactors)) := do
  guard (MoveStart.allowed (MoveStart.start "1E4" [unit]))
  let mut ms := first
  let mut paid := []
  for e in walk x do
    ms ← advance connected ms e
    let .str loc ← ms.get (.str "hex") | none
    paid := paid ++ [(loc,← total ms)]
  guard (MoveStart.allowed (validate connected (← (walk x).getLast?) ms true))
  return paid

def expected (x : Exit) : List (String × MovementFactors) :=
  [("1D4",2),("1C5",3),("1B5",.plusHalf 3),(x.name,4)]

def withoutRoad (x : Exit) : Option Value := do
  validate false (← (walk x).getLast?) (← via false x 3) false

def refusal (x : Exit) :=
  unit ++ " lacks the MF to enter " ++ x.name ++ " (1 MF required, 0.5 MF left)"

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem approved (x : Exit) : receipt true x = some (expected x) := by
  cases x <;> decide +kernel

/-- The merge expanded the diagnostic to include the destination. -/
theorem control (x : Exit) :
    withoutRoad x = some (.str (refusal x)) ∨
    withoutRoad x = some (.str (unit ++ " lacks the MF (0.5) to enter (1)")) := by
  rw [← Engine.message_iff,← Engine.message_iff]
  cases x <;> decide +kernel

def Permitted (b : Boards.Board01.SightBoard) (x : Exit) : Prop :=
  ∃ (α : Type) (dec : DecidableEq α) (first : PlayerTurn.Journal α), ∃ approvals later result,
    letI := dec
    Observed first x ∧ Card.replay approvals b first later = some result

theorem discrepancy {b : Boards.Board01.SightBoard} (x : Exit)
    (tariff : Tariff (price b .squadLeaderFourth) x) :
    receipt true x = some (expected x) ∧ ¬Permitted b x := by
  refine ⟨approved x, ?_⟩
  rintro ⟨α,dec,first,consent,later,result,steps,ok⟩
  rw [excluded tariff steps consent later] at ok
  cases ok

theorem unsound {b : Boards.Board01.SightBoard} (x : Exit)
    (tariff : Tariff (price b .squadLeaderFourth) x) :
    ¬Refinement.Sound (fun k => receipt true k = some (expected k)) (Permitted b) := by
  obtain ⟨accepted, illegal⟩ := discrepancy x tariff
  exact fun sound => illegal (sound x accepted)

open Boards.Board01 in
theorem standard_discrepancy (x : Exit) :
    receipt true x = some (expected x) ∧ ¬Permitted standard x :=
  discrepancy x (standard_tariff x)

open Boards.Board01 in
theorem standard_unsound :
    ¬Refinement.Sound (fun k => receipt true k = some (expected k)) (Permitted standard) :=
  unsound .a5 (standard_tariff .a5)

end OpenASL.Road
