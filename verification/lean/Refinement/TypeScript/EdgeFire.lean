import Refinement.TypeScript.FireDecision
import Refinement.TypeScript.Selectors

namespace OpenASL.EdgeFire
open TypeScript Play

set_option maxHeartbeats 3700000
set_option maxRecDepth 8192
set_option Elab.async false

def near := "ge.1.1.ge.467.1"
def across := "ge.1.0.ge.467.2"
def distant := "ge.1.0.ge.467.1"

def decl := Value.object [("units",.array []),("sw",.array [.str Fire.gun]),("target",.str "1K4")]

def path := typescript% "packages/rules/src/sl/penetration.ts" "penetrated"

def inputs := typescriptBindings% "packages/rules/src/sl/penetration.ts" ["MG_TYPES","levelOf"]

def ids := typescript% "packages/rules/src/sl/penetration.ts" "local:penetrate:ids:penetrated"
def fp := typescript% "packages/rules/src/sl/penetration.ts" "local:penetrate:fp:penetrated"
def column := typescript% "packages/rules/src/sl/penetration.ts" "local:penetrate:column:penetrated"

def occupant : String → Option String
  | "1K4" => some distant | "1J3" => some near | "1K3" => some across
  | _ => none

/-- Only the candidates returned by the two ray filters are supplied.
    The target building stops both lines. Their ordering and the two
    distance readings are also checked in the source runtime. -/
def reads (reverse : Bool) : Host
  | "hex", [.str site] => do
    guard (["1J2","1K4","1K3","1J3"].contains site)
    return .object [("elevation",.num 0)]
  | "distance", [.str "1J2",.str dst] => do
    guard (occupant dst).isSome
    return .num (if dst == "1K4" then 2 else 1)
  | "unitsAt", [_,.str dst,.str "ru"] | "personnelAt", [_,.str dst,.str "ru"] => do
    guard (occupant dst).isSome
    return .array []
  | "unitsAt", [_,.str dst,.str "ge"] => do
    return .array [.object [("id",.str (← occupant dst))]]
  | "targetHexHindrance", [_,.str "1K4"] => some .undefined
  | "hasLos", [_,.str "1J2",.str "1K4"] => some (.bool true)
  | "lines", [_,.str "1J2",.str "1K4",.num 20] =>
    let rows := ["1J3","1K3"].map fun h => Value.array [.str h,.str "1K4"]
    some (.array (if reverse then rows.reverse else rows))
  | "furtherHexes", [_,.array [.str h,.str "1K4"],.str "1J2",.str "1K4",.str "ru"] =>
    some (.array [.str h])
  | "swHeldBy", [_,.str id] => do
    guard (id == Fire.carrier)
    return .array [Fire.gunPiece]
  | "firerLos", [_,.str "1J2",_] => some (.object [("hindrance",.num 0)])
  | "emptyObject", [.object []] => some (.array [])
  | _,_ => none

private def setup : Option Value := do
  let .object fields := Fire.environment | none
  let .object st ← fields.lookup "statics" | none
  return .object (("statics",.object (("tables",← Tables.tables) :: st)) :: fields.filter (fun p => p.1 != "statics"))

def evaluate (reverse : Bool) : Option (String × Int × Int) := do
  let env ← setup
  let scope ← Fire.scope
  let hooks ← Fire.modifiers.mapM Query.hook
  let vm := machine (Query.dispatch (reads reverse) scope env (Query.sorted hooks) Fire.empty 10) 90
  let attack ← vm.run scope Fire.makeAttack [env,decl,.str "prep",.str "ru"]
  let outside := ["hasLos","lines","furtherHexes"].map (fun name => (name,Value.external name))
  let names ← vm.bindings (outside ++ scope) (inputs ++ [("attackFp", Fire.strength)] ++
    typescriptBindings% "packages/rules/src/sk1/fire.ts" ["iftColumn"])
  let .dict [(hex,.array [mg])] ← vm.run names path [env,attack] | none
  let locals := [("attack",attack),("ctx",env),("hex",Value.str hex),("mgs",.array [mg])] ++ names
  let selected ← vm.eval locals ids
  let .num value ← vm.eval (("ids",selected) :: locals) fp | none
  let .num col ← vm.eval (("fp",.num value) :: ("ids",selected) :: locals) column | none
  return (hex,value,col)

theorem selected (reverse : Bool) :
    evaluate reverse = some (if reverse then "1K3" else "1J3", 4, 4) := by
  cases reverse <;> decide +kernel

def j2 : Hex := ⟨9,-2⟩
def k4 : Hex := ⟨10,-1⟩

def hex (left : Bool) : Hex := if left then ⟨10,-2⟩ else ⟨9,-1⟩
def victim (left : Bool) : CounterId := if left then ⟨8⟩ else ⟨9⟩
def name (left : Bool) : String := if left then "1K3" else "1J3"
def gun := FireDeclaration.Source.support ⟨34⟩ ⟨35⟩

def plan (left : Bool) (first : Option Hex) : InfantryFire.Plan :=
  ⟨⟨k4,[gun]⟩,[],fun _ => .ground,.ground,{},fun _ => ⟨first,left⟩⟩

def lane (left : Bool) : Penetration.Lane :=
  ⟨gun,j2,k4,(plan left (some (hex left))).ray ⟨35⟩,4,.ground⟩

theorem crossing (left : Bool) :
    (lane left).entry (hex left) = some 3 ∧ (lane left).entry (hex (!left)) = none ∧
    (lane left).entry k4 = some 6 := by
  cases left <;> decide +kernel

def soldiers : List Penetration.Occupant :=
  [⟨⟨7⟩,.second,k4,false⟩,⟨⟨8⟩,.second,hex true,false⟩,⟨⟨9⟩,.second,hex false,false⟩]

theorem may_choose (left : Bool) :
    (lane left).declared .first soldiers = true := by
  cases left <;> decide +kernel

/-- Only the chosen secondary hex is observed here. The ground-level
    K4 shot, its firer and the two eligible earlier targets are fixed. -/
def Choice (site : String) : Prop :=
  ∃ left, (lane left).declared .first soldiers = true ∧ name left = site

theorem incomplete :
    ¬Refinement.Complete (fun site => (evaluate false).map Prod.fst = some site) Choice := by
  intro valid
  have wrong := valid (name true) ⟨true,may_choose true,rfl⟩
  rw [selected] at wrong
  simp [name] at wrong

def roll : Dice.Pair := ⟨⟨2,by decide⟩,⟨6,by decide⟩⟩

/-- One stationary squad operating the card MMG, no leader or cover. -/
def secondary (left : Bool) : Option Morale.Result := do
  let .machineGun mg ← SL1.Card.data.face ⟨35⟩ | none
  let p ← Firepower.contribution mg.fire j2 (hex left) false false false
  FireResolution.resolve FireResolution.fourthEdition [p] roll 0

def result (reverse : Bool) : Option Value := do
  let (_,_,col) ← evaluate reverse
  Tables.ift col.toNat roll.sum

theorem misses_check (left : Bool) :
    result left = some (Tables.outcome .noEffect) ∧ secondary left = some (.morale 0) := by
  constructor
  · unfold result
    rw [selected]
    rfl
  · cases left <;> decide +kernel

/-- Ground-level, unled, stationary shot with one MMG and one earlier
    open-ground target. The output records both the site and IFT result. -/
def Allowed (out : String × Morale.Result) : Prop :=
  ∃ left, (lane left).declared .first soldiers = true ∧
    name left = out.1 ∧ secondary left = some out.2

def Reported (out : String × Morale.Result) : Prop :=
  (evaluate false).map Prod.fst = some out.1 ∧ result false = some (Tables.outcome out.2)

theorem unsound : ¬Refinement.Sound Reported Allowed := by
  intro valid
  have observed : Reported (name false,.noEffect) := by
    refine ⟨?_,(misses_check false).1⟩
    rw [selected]
    rfl
  obtain ⟨left,_,_,eq⟩ := valid _ observed
  rw [(misses_check left).2] at eq
  cases eq

end OpenASL.EdgeFire
