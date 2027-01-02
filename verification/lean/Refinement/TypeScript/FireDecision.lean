import Refinement.TypeScript.MoveStart
import Refinement.TypeScript.Declarations

namespace OpenASL.Fire
open TypeScript Play

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

def common := MoveStart.functions ++
  typescriptBindings% "packages/rules/src/common/location.ts" ["mapOf","isGroundLoc","hexOfLoc","locExists","adjacentLocs"] ++
  typescriptBindings% "packages/rules/src/common/pieces.ts"
    ["otherSide","isSwDef","isGunDef","isVehicleDef","isWeaponDef","hexOf"] ++
  typescriptBindings% "packages/rules/src/sk1/status.ts"
    ["inherentOf","sw","vehicleIfe","weapon","isMalf","firedMarker"] ++
  typescriptBindings% "packages/rules/src/sl/defensiveFire.ts" ["RETURNED","slReturned"] ++
  typescriptBindings% "packages/rules/src/sl/fire.ts" ["allLmgs"] ++
  typescriptBindings% "packages/rules/src/sk1/firePhases.ts" ["PHASE_FIRE_MODE"]

def dependencies := typescriptBindings% "packages/rules/src/sk1/fire.ts"
  ["directorsOf","FIRE_LOG","fireLog","isRofShot","directorIllegal","pairKey","fgTarget","vehicleArmament","outsideHexFg",
   "firerLoc","fgLoc","partLoc","ownFpForfeited","fireGroupContiguous","friendlyOnlyTarget",
   "isFt","isDc","isAtr","isMg","isSwMg","weaponRange","weaponFp","MG_DIRECTION_RANGE",
   "leaderSwBar","swUsedBy","swUsedEarlier","targetsIn","fireTargetsAt","partBaseFp","firerFpParts"]

def basic := typescript% "packages/rules/src/sk1/fire.ts" "basicIllegal"
def makeAttack := typescript% "packages/rules/src/sk1/fire.ts" "buildAttack"
def strength := typescript% "packages/rules/src/sk1/fire.ts" "attackFp"
def command := typescript% "packages/rules/src/sk1/firePhases.ts" "action:fire:contract"

def legality :=
  typescriptHooks% "packages/rules/src/sk1/fire.ts" ["sk1.fire.legal.basic","sk1.fire.legal.action"] ++
  typescriptHooks% "packages/rules/src/sl/movement.ts" ["sl.fire.heavyLoad"] ++
  typescriptHooks% "packages/rules/src/sl/berserk.ts" ["sl.berserk.noPrepFire"] ++
  typescriptHooks% "packages/rules/src/sl/defensiveFire.ts" ["sl.fire.returnedOnly"] ++
  typescriptHooks% "packages/rules/src/sl/fire.ts" ["sl.mg.lmgPair"]

/-- Subsequent shots are suppressed in SL. For stationary Soviet units
    the inherited advancing-fire adjustment is suppressed as well. -/
def modifiers := typescriptHooks% "packages/rules/src/sk1/fire.ts"
  ["sk1.fp.pbf","sk1.fp.long-range","sk1.fp.pinned","sk1.fp.smc-mg-area",
   "sk1.fp.mg-long-area","sk1.fp.assault-fire"]

def empty := ["loc.adjacent","unit.actionIllegal","fire.fgLoc","fire.targetLocations","fire.targetsSeen","fire.swLongRange"]

def squad := "ru.9.0.ru.628.1"
def carrier := "ru.6.0.ru.447.1"
def gun := "ru.6.0.ru.447.1.sw1"

inductive Example where
  | emptyHex | repeatedSquad | repeatedGun
  deriving Repr, DecidableEq

def Example.target : Example → String
  | .emptyHex => "1F4"
  | .repeatedSquad => "1F5"
  | .repeatedGun => "1I7"

def Example.distance : Example → Int
  | .emptyHex => 1
  | .repeatedSquad => 2
  | .repeatedGun => 5

def Example.units : Example → List String
  | .emptyHex => [squad]
  | .repeatedSquad => [squad,squad]
  | .repeatedGun => []

def Example.weapons : Example → List String
  | .repeatedGun => [gun,gun]
  | _ => []

def Example.decl (x : Example) := Value.object [
  ("units",.array (x.units.map Value.str)),("sw",.array (x.weapons.map Value.str)),("target",.str x.target)]

def Example.defenders : Example → List String
  | .emptyHex => []
  | .repeatedSquad => ["ge.0.0.ge.467.1","ge.0.0.ge.467.2","ge.0.1.ge.467.1","ge.0.2.ge.L91.1"]
  | .repeatedGun => ["ge.2.0.ge.467.1","ge.2.0.ge.467.2","ge.2.0.ge.467.3","ge.2.1.ge.L92.1"]

def piece (id defId kind key loc : String) := Value.object [
  ("id",.str id),("defId",.str defId),("side",.str "ru"),
  ("loc",.object [("kind",.str kind),(key,.str loc)]),("tags",.object [])]

def gunPiece := piece gun "ru.MMG" "held" "by" carrier

def environmentWith (pieces : Scope) := Value.object [
  ("state",.object [("attacker",.str "ru"),("sides",.array [.str "ge",.str "ru"]),
    ("phase",.str "PFPh"),("ext",.object []),("hexMarkers",.object []),
    ("pieces",.object pieces)]),
  ("statics",.object [("scenario",.object [("ruleset",.str "squad-leader")]),
    ("map",.object [("hex",.external "hex"),("distance",.external "distance"),("los",.external "los"),
      ("neighbors",.external "neighbors")]),
    ("counters",.object [
      ("ru.L102",.object [("kind",.str "leader")]),
      ("ru.L91",.object [("kind",.str "leader")]),
      ("ru.628",.object [("kind",.str "squad"),("range",.num 2),("fp",.num 6)]),
      ("ru.447",.object [("kind",.str "squad"),("range",.num 4),("fp",.num 4)]),
      ("ru.MMG",.object [("kind",.str "sw"),("type",.str "MMG"),("range",.num 10),("fp",.num 4)])])]),
  ("query",.external "query")]

def environment := environmentWith [
  (squad,piece squad "ru.628" "hex" "hex" "1F3"),
  (carrier,piece carrier "ru.447" "hex" "hex" "1J2"),
  (gun,gunPiece)]

def scope : Option Scope := do
  let builtins : Scope := [
    ("Object",.object [("entries",.external "emptyObject"),("keys",.external "emptyObject"),
       ("values",.external "emptyObject")]),
    ("Math",.object [("max",.external "Math.max")])]
  let outside := ["unitsAt","personnelAt","swHeldBy","firerLos","targetHexHindrance"]
  (machine closed 64).bindings (outside.map (fun k => (k,Value.external k)) ++ builtins)
    (common ++ dependencies ++ [("basicIllegal",basic)])

def reads (x : Example) : Host
  | "emptyObject", [.object []] => some (.array [])
  | "hex", [.str site] => do
    guard (site == x.target)
    return .object []
  | "distance", [.str src,.str dst] => do
    guard (src == (if x == .repeatedGun then "1J2" else "1F3") && dst == x.target)
    return .num x.distance
  | "unitsAt", [_,.str dst,.str "ru"] | "personnelAt", [_,.str dst,.str "ru"] => do
    guard (dst == x.target)
    return .array []
  | "unitsAt", [_,.str dst,.str "ge"] => do
    guard (dst == x.target)
    return .array (x.defenders.map fun id => .object [("id",.str id)])
  | "swHeldBy", [_,.str id] => do
    guard (id == carrier)
    return .array [gunPiece]
  | "firerLos", [_,.str src,_] => do
    guard (src == (if x == .repeatedGun then "1J2" else "1F3"))
    return .object [("hindrance",.num 0)]
  | "targetHexHindrance", [_,.str dst] => do
    guard (dst == x.target)
    return .undefined
  | _, _ => none

def submission (x : Example) : Option Engine.Invocation := do
  Engine.invocation (reads x) (← scope) environment legality empty command {id := "d125"}
    [("type",.str "fire"),("decl",x.decl)]

def validate (x : Example) := (submission x).bind Engine.Invocation.validate

def attack (x : Example) : Option Value := do
  let names ← scope
  let host := Query.dispatch (reads x) names environment [] empty 10
  (machine host 80).run names makeAttack [environment,x.decl,.str "prep",.str "ru"]

def power (x : Example) : Option Value := do
  let names ← scope
  let host := Query.dispatch (reads x) names environment (Query.sorted (← modifiers.mapM Query.hook)) empty 10
  (machine host 80).run names strength [environment,← attack x]

private def reports (x : Example) (fp : Int) : Bool :=
  match validate x, power x with
  | some .null, some (.num actual) => actual == fp
  | _,_ => false

private theorem computed {x : Example} {fp : Int} (h : reports x fp = true) :
    validate x = some .null ∧ power x = some (.num fp) := by
  unfold reports at h
  generalize validate x = v, power x = p at *
  split at h
  · simp at h
    subst fp
    exact ⟨rfl,rfl⟩
  · contradiction

theorem squad_result : validate .repeatedSquad = some .null ∧ power .repeatedSquad = some (.num 12) := by
  apply computed
  decide +kernel

theorem gun_result : validate .repeatedGun = some .null ∧ power .repeatedGun = some (.num 8) := by
  apply computed
  decide +kernel

theorem empty_result : validate .emptyHex = some .null ∧ power .emptyHex = some (.num 12) := by
  apply computed
  decide +kernel

open SL1 FireDeclaration

def Example.fp : Example → Int
  | .repeatedGun => 8
  | _ => 12

def Approved (x : Example) : Prop :=
  validate x = some .null ∧ power x = some (.num x.fp)

theorem approved (x : Example) : Approved x := by
  cases x
  · exact empty_result
  · exact squad_result
  · exact gun_result

theorem proceeds (x : Example) :
    ∃ call, submission x = some call ∧ ∀ step auto, Engine.submit (submission x) step auto =
      ((step call.state call.action).bind (auto · "auto")).map Except.ok :=
  Engine.proceeds (i := submission x) (approved x).1

/-- Preserve the identity of both firing counters in one declaration.
    For the empty target preserve the target and original occupancy. -/
def Observed (first : PlayerTurn.Journal α) : Example → Prop
  | .emptyHex => ∃ id, .fire (.declare .first id) ∈ first.prep.events ∧
      (first.prep.plans id).target = ⟨5,2⟩ ∧ ∀ i, Setup.position first.placements i ≠ some ⟨5,2⟩
  | .repeatedSquad => ∃ a ∈ ordinaryAttacks first.prep,
      a.sources.map Source.firingCounter = [⟨41⟩,⟨41⟩]
  | .repeatedGun => ∃ a ∈ ordinaryAttacks first.prep,
      a.sources.map Source.firingCounter = [⟨35⟩,⟨35⟩]

theorem no_replay [DecidableEq α] {first : PlayerTurn.Journal α} (x : Example)
    (observed : Observed first x) (approvals : MatchOptions.Confirmations)
    (board : Boards.Board01.SightBoard) (later : List (PlayerTurn.TurnLog α)) :
    Approved x ∧ Card.replay approvals board first later = none := by
  refine ⟨approved x,?_⟩
  cases x with
  | emptyHex =>
    obtain ⟨_,declared,site,empty⟩ := observed
    exact empty_rejected declared (by rwa [site]) approvals board later
  | repeatedSquad | repeatedGun =>
    obtain ⟨a,member,twice⟩ := observed
    have sub {p : CounterId} (eq : a.sources.map Source.firingCounter = [p,p]) :
        [p,p].Sublist (a.sources.map Source.firingCounter) := by
      rw [eq]
      exact List.Sublist.refl _
    exact repeated_rejected ⟨first.turn,List.mem_cons_self,_,.prep,a,member,sub twice⟩ approvals board

def Permitted (x : Example) : Prop :=
  ∃ (α : Type) (dec : DecidableEq α) (first : PlayerTurn.Journal α), ∃ approvals board later result,
    letI := dec
    Observed first x ∧ Card.replay approvals board first later = some result

theorem rejected (x : Example) : ¬Permitted x := by
  rintro ⟨α,dec,first,approvals,board,later,_,obs,ok⟩
  have none := (no_replay x obs approvals board later).2
  rw [none] at ok
  contradiction

theorem unsound : ¬Refinement.Sound Approved Permitted :=
  fun sound => rejected .repeatedSquad (sound _ squad_result)

end OpenASL.Fire
