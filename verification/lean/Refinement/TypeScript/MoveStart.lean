import Refinement.TypeScript.Engine
import Refinement.TypeScript.Movement

namespace OpenASL.MoveStart
open TypeScript Play

def functions :=
  typescriptBindings% "packages/rules/src/common/location.ts" ["locKey","locOf","locId"] ++
  typescriptBindings% "packages/rules/src/common/pieces.ts" ["statics","defOf","isMmcDef","isSmcDef"] ++
  typescriptBindings% "packages/rules/src/sk1/status.ts"
    ["T","pieceOf","mmc","smc","fireMarker","isBroken","isPinned","inMelee","isGoodOrder","actionIllegal"] ++
  typescriptDependencies% "packages/rules/src/sk1/movement.ts"
    "hook:sk1.move.can-start" ["movementFireRefusal"] ++
  typescriptBindings% "packages/rules/src/sk1/moveState.ts" ["MOVE","moveState","moveLoc"] ++
  typescriptBindings% "packages/rules/src/sk1/scenario.ts" ["QUEUE_POS","queueBlocked"] ++
  typescriptBindings% "packages/rules/src/sl/movement.ts" ["leaderLoadIllegal"] ++
  typescriptBindings% "packages/rules/src/sl/berserk.ts" ["SL_BERSERK","isSlBerserk"]

def callbacks :=
  typescriptHooks% "packages/rules/src/sk1/movement.ts" ["sk1.move.can-start"] ++
  typescriptHooks% "packages/rules/src/sk1/scenario.ts" ["sk1.queue.move"] ++
  typescriptHooks% "packages/rules/src/sl/movement.ts" ["sl.move.plainOnly"] ++
  typescriptHooks% "packages/rules/src/sl/berserk.ts" ["sl.berserk.start"]

def validation := typescript% "packages/rules/src/sk1/movement.ts" "action:move.start:contract"

/-- The SL1 ruleset registers no unit.actionIllegal contribution. The
    runtime comparison checks this and the four movement registrations. -/
def validate (env : Value) (request : Engine.Request) (action : Scope) : Option Value := do
  let scope ← (machine closed 64).bindings [] functions
  Engine.validate closed scope env callbacks ["unit.actionIllegal"] validation request action

/-- Ground-level guards at the start of Movement, after both sides
    passed Rally and the Russian player passed Prep Fire. -/
def position (place : String) (ids : List String) (ext extra : Scope := []) : Value :=
  let loc : Value := .object [("kind",.str "hex"),("hex",.str place)]
  let pieces := ids.map fun id => (id,Value.object [
    ("id",.str id),("loc",loc),("tags",.object [("force",.num 9)]),
    ("side",.str "ru"),("defId",.str "ru.628")])
  .object [
    ("state",.object [("attacker",.str "ru"),("phase",.str "MPh"),("ext",.object ext),
      ("pieces",.object pieces),("hexMarkers",.object [])]),
    ("statics",.object (extra ++ [("scenario",.object [("ruleset",.str "squad-leader"),("month",.num 10)]),
      ("counters",.object [("ru.628",.object [("kind",.str "squad")])])])),
    ("query",.external "query")]

def beginMove (request : Engine.Request) (place : String) (units : List String) :=
  validate (position place units) request [("type",.str "move.start"),("units",.array (units.map Value.str))]

def start := beginMove {id := "d129"}

def allowed : Option Value → Bool
  | some .null => true
  | _ => false

def pair := ["ru.9.0.ru.628.1","ru.9.0.ru.628.2"]
def three := ["ru.9.0.ru.628.4","ru.9.0.ru.628.5","ru.9.0.ru.628.6"]

theorem null_iff (v : Option Value) : allowed v = true ↔ v = some .null := by
  cases v with
  | none => simp [allowed]
  | some v => cases v <;> simp [allowed]

set_option maxHeartbeats 1500000 in
theorem no_leader :
    start "1F3" pair = some .null ∧ start "1G3" three = some .null := by
  rw [← null_iff,← null_iff]
  decide +kernel

theorem decision_checks :
    beginMove {id := "d129", side := "ge"} "1F3" pair = some (.str "It is ru's decision") ∧
    beginMove {id := "d129", reply := some "d118"} "1F3" pair =
      some (.str "Action answers a stale decision") := by
  simp only [← Engine.message_iff]
  decide +kernel

end OpenASL.MoveStart
