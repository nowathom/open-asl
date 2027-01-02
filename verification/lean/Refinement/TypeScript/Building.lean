import Refinement.TypeScript.Victory

namespace OpenASL.Victory
open TypeScript Play SL1

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive Visitor where
  | leader | squad
  deriving DecidableEq, Repr

inductive Objective where
  | f5 | k5
  deriving DecidableEq, Repr

def Objective.arrival : Objective → String
  | .f5 => "1F5" | .k5 => "1J4"

def Objective.mover : Objective → Visitor → String
  | .f5,.leader => "ru.9.1.ru.L102.1"
  | .f5,.squad => "ru.9.0.ru.628.1"
  | .k5,.leader => "ru.6.1.ru.L91.1"
  | .k5,.squad => "ru.6.0.ru.447.1"

def Objective.counter : Objective → Visitor → String
  | .f5,.leader => "ru.L102"
  | .f5,.squad => "ru.628"
  | .k5,.leader => "ru.L91"
  | .k5,.squad => "ru.447"

def Objective.home : Objective → Card.Home
  | .f5 => .f5 | .k5 => .k5

def Objective.hex : Objective → Hex
  | .f5 => ⟨5,3⟩ | .k5 => ⟨9,0⟩

def Objective.leanId : Objective → Visitor → CounterId
  | .f5,.leader => ⟨40⟩ | .f5,.squad => ⟨41⟩
  | .k5,.leader => ⟨33⟩ | .k5,.squad => ⟨34⟩

def Visitor.kind : Visitor → String
  | .leader => "leader" | .squad => "squad"

def gains := typescript% "packages/rules/src/sk1/scenario.ts" "controlGains"

private def predicate (f : Tree) (o : Objective) (v : Visitor) : Option Value := do
  let piece := Value.object [("side",.str "ru"),("id",.str (o.mover v)),("defId",.str (o.counter v)),
    ("tags",.object []),("loc",.object [("kind",.str "hex"),("hex",.str o.arrival)])]
  let env := Value.object [
    ("state",.object [("hexMarkers",.object [])]),("query",.external "query"),
    ("statics",.object [("counters",.object [(o.counter v,.object [("kind",.str v.kind)])])])]
  let names ← (machine closed 64).bindings [] (MoveStart.functions ++
    typescriptBindings% "packages/rules/src/sk1/scenario.ts" ["controlGainer"])
  Query.evaluate closed names env [] ["control.smcGains","control.gains","control.denies"] f [piece,.str "building",.null]

def denies := typescript% "packages/rules/src/sk1/scenario.ts" "controlDenies"

def eligible := predicate gains

theorem present (o : Objective) (v : Visitor) :
    predicate denies o v = some (.bool true) := by
  cases o <;> cases v <;> rfl

theorem qualifies (o : Objective) (v : Visitor) :
    eligible o v = some (.bool (v == .squad)) := by
  cases o <;> cases v <;> rfl

theorem visited (o : Objective) (earlier : List Card.Visit) :
    Card.lastSide o.home (earlier ++ [(.first,o.hex)]) = .first := by
  rw [Card.lastSide_append,if_pos]
  cases o <;> decide +kernel

def buildings := typescript% "packages/rules/src/sk1/scenario.ts" "each:nextControl:buildingHexes"

def inCc := typescript% "packages/rules/src/sk1/scenario.ts" "local:nextControl:inCc"

/-- One iteration of the building update on a complete footprint. The
    two side sets are indexed by the sole visitor's actual entry hex. -/
def update (o : Objective) (prior : String) (present good : Bool) : Option String := do
  let id := key o.home
  let ctx := Value.object [("state",.object [("hexMarkers",.object [])])]
  let sites := o.home.names.map fun h => Value.str ("1" ++ h)
  let host : Host := fun name args => match name,args with
    | "buildingHexes",[.object []] => some (.dict [(id,.array sites)])
    | _,_ => none
  let vm := machine host 54
  let cc ← vm.eval [("ctx",ctx)] inCc
  let index := fun b : Bool => Value.dict (if b then [(o.arrival,.set ["ru"])] else [])
  let start := Value.object [("buildings",.object [(id,.str prior)])]
  let frame ← vm.exec [("next",start),("map",.object []),("buildingHexes",.external "buildingHexes"),
    ("inCc",cc),("inBuilding",index present),("goodInBuilding",index good)] buildings
  guard frame.returned.isNone
  let record ← (← frame.scope.lookup "next").get (.str "buildings")
  let .str result ← record.get (.str id) | none
  return result

theorem retained (o : Objective) (prior : Turn.PlayerTurn) :
    update o (side prior) false false = some (side prior) := by
  cases o <;> cases prior <;> decide +kernel

theorem occupied (o : Objective) (prior : Turn.PlayerTurn) (qualifies : Bool) :
    update o (side prior) true qualifies = some (if qualifies then "ru" else side prior) := by
  cases o <;> cases prior <;> cases qualifies <;> decide +kernel

def captured (o : Objective) (v : Visitor) : Option Bool := do
  let prior ← update o (side .second) false false
  let .bool inBuilding ← predicate denies o v | none
  let .bool good ← eligible o v | none
  let controller ← update o prior inBuilding good
  return controller == "ru"

theorem capture_iff (o : Objective) (v : Visitor) :
    captured o v = some (v == .squad) := by
  unfold captured
  rw [retained, present, qualifies]
  change ((update o (side .second) true (v == .squad)).bind fun owner =>
    some (owner == "ru")) = _
  rw [occupied]
  cases v <;> rfl

/-- Only the side, piece class, on-board status and broken tag are
    observed here. Every support weapon stays with its original bearer. -/
def pieces := Value.object (Card.inventory.zipIdx.map fun (p,n) =>
  let kind := match p.piece.kind .squadLeaderFourth with
    | .squad => "squad" | .leader => "leader" | .support _ => "sw"
  let loc := if kind == "sw" then "held" else "hex"
  ("p" ++ toString n,.object [("side",.str (side p.home.defender)),("defId",.str kind),
    ("loc",.object [("kind",.str loc)]),("tags",.object [])]))

private def tally (controls : Value) (fn : String) (n : Int) : Option Value := do
  let host : Host := fun name args => match name,args with
    | "values",[.object entries] => some (.array (entries.map Prod.snd))
    | "controlState",[_] => some controls
    | _,_ => none
  let vm := machine host 96
  let counters := ["squad","leader","sw"].map fun kind => (kind,Value.object [("kind",.str kind)])
  let env := Value.object [
    ("statics",.object [("counters",.object counters)]),
    ("state",.object [("pieces",pieces),("sides",.array [.str "ge",.str "ru"])])]
  let names ← vm.bindings [("Object",.object [("values",.external "values")]),
    ("controlState",.external "controlState")] (MoveStart.functions ++
    typescriptBindings% "packages/rules/src/common/pieces.ts" ["otherSide"] ++
    typescriptBindings% "packages/rules/src/sk1/vcKinds.ts"
      ["controlSwingTally","unbrokenStrength","squadRatioTally"])
  let conditions ← (← scenario).get (.str "victory")
  let branches ← (← conditions.get (.num 0)).get (.str "of")
  vm.apply (← names.lookup fn) [env, ← branches.get (.num n)]

private def counts (v : Value) (a b : String) : Option (Nat × Nat) := do
  let .num (.ofNat x) ← v.get (.str a) | none
  let .num (.ofNat y) ← v.get (.str b) | none
  return (x,y)

def strengths : Option (Nat × Nat) := do
  counts (← tally (.object []) "squadRatioTally" 1) "mine" "theirs"

/-- Vacated German buildings. A qualifying visitor of the only
    occupying side replaces the prior controller. -/
def owners (left right : Bool) : List String :=
  objectives.map fun h =>
    if (h == .f5 && left) || (h == .k5 && right) then "ru" else side h.defender

def swing (left right : Bool) : Option (Nat × Nat) := do
  let buildings := Value.object ((objectives.map key).zip ((owners left right).map Value.str))
  counts (← tally (.object [("buildings",buildings)]) "controlSwingTally" 0) "taken" "lost"

theorem strengths_exact : strengths = some (21,13) := by decide +kernel

theorem swing_exact (a b : Bool) :
    swing a b = some (a.toNat + b.toNat,0) := by
  cases a <;> cases b <;> decide +kernel

def observed (f k : Visitor) : Option Value := do
  let a ← captured .f5 f
  let b ← captured .k5 k
  let (t,l) ← swing a b
  let (r,g) ← strengths
  victory t l r g

theorem observed_exact (f k : Visitor) :
    observed f k = some (.str (if f == .squad && k == .squad then "ru" else "ge")) := by
  let a := f == Visitor.squad
  let b := k == Visitor.squad
  unfold observed
  rw [capture_iff, capture_iff]
  change ((swing a b).bind fun counts => strengths.bind fun numbers =>
    victory counts.1 counts.2 numbers.1 numbers.2) = _
  rw [swing_exact, strengths_exact]
  change victory (a.toNat + b.toNat) 0 21 13 = _
  rw [score_exact]
  unfold a b
  cases f <;> cases k <;> rfl

/-- Two uncontested captures, with no German gains or casualties.
    The runtime decoder checks these hypotheses after full card replay. -/
def TwoCaptures (s : PlayerTurn.Boundary α) : Prop :=
  Card.occupied s .first .f5 = true ∧ Card.occupied s .first .k5 = true ∧
  Card.taken s .first = 2 ∧ Card.taken s .second = 0 ∧
  Card.unbrokenSquads s .first = 21 ∧ Card.unbrokenSquads s .second = 13

instance (s : PlayerTurn.Boundary α) : Decidable (TwoCaptures s) := by
  unfold TwoCaptures
  infer_instance

theorem wrong_winner (f k : Visitor) (leader : f = .leader ∨ k = .leader)
    {s : PlayerTurn.Boundary α} (held : TwoCaptures s) :
    observed f k = some (.str "ge") ∧ Card.victor s = .first := by
  constructor
  · rw [observed_exact]
    cases f <;> cases k <;> first | rfl | simp at leader
  · obtain ⟨_,_,gained,conceded,russian,german⟩ := held
    unfold Card.victor
    rw [gained, conceded, russian, german]
    rfl

theorem unsound (f k : Visitor) (leader : f = .leader ∨ k = .leader)
    {s : PlayerTurn.Boundary α} (held : TwoCaptures s) :
    ¬Refinement.Sound (fun w => observed f k = some (.str (side w)))
      (fun w => Card.Verdict Card.playerTurns s (some w)) := by
  obtain ⟨observedGe,wonRu⟩ := wrong_winner f k leader held
  intro valid
  have wrong := (Card.adjudicate_iff _ _ _ (Nat.le_refl _)).mpr (valid .second observedGe)
  simp [Card.adjudicate,wonRu] at wrong

end OpenASL.Victory
