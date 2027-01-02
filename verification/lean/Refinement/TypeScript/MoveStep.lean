import Refinement.TypeScript.MoveStart

namespace OpenASL.MoveStep
open TypeScript MoveStart Play

def functions := MoveStart.functions ++
  typescriptBindings% "packages/rules/src/common/location.ts"
    ["mapOf","hexOfLoc","isGroundLoc","adjacentLocs"] ++
  typescriptBindings% "packages/rules/src/sk1/status.ts" ["squadEquivalents"] ++
  typescriptBindings% "packages/rules/src/sk1/terrain.ts"
    ["SMOKE12","smoke12Counters","smokeGrenades","smokeIn","inPlay","terrainOf","grainInSeason",
     "hasFeature","isRoadHex","isWoodsRoad","smokeColumns","columnsAt","inSmoke"] ++
  typescriptBindings% "packages/rules/src/sl/movement.ts"
    ["MAX_UNITS","MAX_SQUADS","MAX_WEAPON_PP","ROAD_MF","overstacked","mfLeft","stackStepIllegal"] ++
  typescriptBindings% "packages/rules/src/sk1/movement.ts"
    ["OPEN_STACK_LIMIT","stackLimit","stackCap","mustLeaveBypass","assaultAllMf","roadSideTo",
     "stepCost","stepIllegal","stepRefusal"] ++
  typescriptDependencies% "packages/rules/src/sk1/movement.ts"
    "action:move.step:contract" ["waitingAfterStep"]

def callbacks :=
  typescriptHooks% "packages/rules/src/sk1/terrain.ts"
    ["sk1.terrain.grain-season","sk1.move.terrain-cost","sk1.move.smoke-cost"] ++
  typescriptHooks% "packages/rules/src/sk1/movement.ts" ["sk1.move.stepCost.base"] ++
  typescriptHooks% "packages/rules/src/sl/movement.ts"
    ["sl.move.road","sl.stack.moving","sl.stack.step","sl.stack.end"] ++
  typescriptHooks% "packages/rules/src/sl/berserk.ts" ["sl.berserk.step","sl.berserk.keepGoing"]

def step := typescript% "packages/rules/src/sk1/movement.ts" "action:move.step:contract"
def finish := typescript% "packages/rules/src/sk1/movement.ts" "action:move.end:contract"

structure Route where
  fromSite : String
  toSite : String
  neighbors : List String
  terrain : String
  cost : Int
  units : List String
  endId : String

def f3 : Route := ⟨"1F3","1F4",["1F2","1G3","1G4","1F4","1E4","1E3"],"open",1,pair,"d140"⟩
def g3 : Route := ⟨"1G3","1H2",["1G2","1H2","1H3","1G4","1F3","1F2"],"woods",2,three,"d141"⟩

def externals (names : List String) : Scope := names.map fun n => (n,.external n)

def scope := (machine closed 64).bindings
  (("Math",.object [("min",.external "Math.min"),("max",.external "Math.max")]) ::
    externals ["smoke58Counters","swHeldBy","knownEnemyOccupantsAt","personnelAt"]) functions

def environment (r : Route) (entered : Bool) : Value :=
  let loc := if entered then r.toSite else r.fromSite
  let field := fun n => Value.object (r.units.map fun id => (id,.num n))
  let ms := Value.object [
    ("units",.array (r.units.map Value.str)),("hex",.str loc),("off",.null),
    ("allowance",field 4),("spent",field (if entered then r.cost else 0)),
    ("assault",.bool false),("hexesEntered",.num (if entered then 1 else 0)),("roadOnly",.bool false)]
  position loc r.units [("sk1.move",ms)] [
    ("map",.object (externals ["hex","offboardHex","neighbors","roadHexside"])),
    ("terrain",.object [(r.terrain,.object [("mf",.num r.cost)])])]

/-- The selected map facts and piece-index reads are checked by observe.mjs
    both before and after the step. All other host calls fail closed. -/
def observations (r : Route) (entered : Bool) : Host
  | "hex", [.str dst] => do
    guard (dst == r.toSite)
    return .object [("terrain",.str r.terrain)]
  | "offboardHex", [.str dst] => do
    guard (dst == r.toSite)
    return .undefined
  | "neighbors", [.str src] => do
    guard (src == r.fromSite)
    return .array (r.neighbors.map Value.str)
  | "roadHexside", [.str src,.str dst] => do
    guard (src == r.fromSite && dst == r.toSite)
    return .bool false
  | "smoke58Counters", [.undefined] => some (.array [])
  | "swHeldBy", [_,.str id] => do
    guard (r.units.contains id)
    return .array []
  | "knownEnemyOccupantsAt", [_,.str dst,.str "ru"] => do
    guard (dst == r.toSite)
    return .array []
  | "personnelAt", [env,.str dst,.str "ru"] => do
    guard (dst == r.toSite)
    if !entered then return .array []
    let pieces ← (← env.get (.str "state")).get (.str "pieces")
    return .array (← r.units.mapM fun id => pieces.get (.str id))
  | _, _ => none

def validate (r : Route) (entered : Bool) : Option Value := do
  let action : Scope := if entered then [("type",.str "move.end")]
    else [("type",.str "move.step"),("to",.str r.toSite)]
  Engine.validate (observations r entered) (← scope) (environment r entered) callbacks
    ["loc.adjacent","hex.inPlay","stack.limit"] (if entered then finish else step)
    {id := if entered then r.endId else "d132"} action

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem entries :
    validate f3 false = some .null ∧ validate g3 false = some .null ∧
    validate f3 true = some .null ∧ validate g3 true = some .null := by
  simp only [← null_iff]
  decide +kernel

/-- The selected substack and the full stack advertised by legalActions.
    The runtime check decodes their IDs and coordinates independently of
    these proofs and checks equality with these two projections. -/
inductive Witness where
  | selected
  | offered

def Witness.route : Witness → Route
  | .selected => f3
  | .offered => g3

def Witness.entry : Witness → Movement.Step
  | .selected => Movement.guards
  | .offered => Movement.offeredGuards

def Approved (w : Witness) : Prop :=
  start w.route.fromSite w.route.units = some .null ∧
  validate w.route false = some .null ∧ validate w.route true = some .null

def Permitted (w : Witness) : Prop := Movement.OpeningEntry w.entry

theorem approved (w : Witness) : Approved w := by
  obtain ⟨stepF,stepG,endF,endG⟩ := entries
  cases w
  · exact ⟨no_leader.1,stepF,endF⟩
  · exact ⟨no_leader.2,stepG,endG⟩

theorem rejected (w : Witness) : ¬Permitted w := by
  cases w
  · exact Movement.guards_rejected
  · exact Movement.offered_rejected

/-- Even restricted to these two traces and observed pre-states, approval
    by the extracted validators does not imply a legal SL1 movement. -/
theorem unsound : ¬Refinement.Sound Approved Permitted :=
  fun sound => rejected .offered (sound _ (approved .offered))

theorem no_replay [DecidableEq α] {first : SL1.PlayerTurn.Journal α}
    (w : Witness) (observed : Movement.ObservedEntry first w.entry)
    (approvals : MatchOptions.Confirmations) (board : Boards.Board01.SightBoard)
    (later : List (SL1.PlayerTurn.TurnLog α)) :
    Approved w ∧ SL1.Card.replay approvals board first later = none :=
  ⟨approved w, Movement.no_completion (rejected w) observed approvals board later⟩

end OpenASL.MoveStep
