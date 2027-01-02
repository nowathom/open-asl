import Scenarios.SL1Standard
import Refinement.TypeScript.FireDecision
import Refinement.TypeScript.SightHistory

namespace OpenASL.SightLine
open Play SL1 TypeScript

def director := "ru.6.1.ru.L91.1"
def defender := "ge.0.1.ge.467.1"
def site := "1G6"

def Method.units (m : Method) := if m == .gun then [] else [Fire.carrier]
def Method.directors (m : Method) := if m == .directed then [director] else []
def Method.fp (m : Method) : Int := if m == .gun then 4 else 6

def Method.decl (m : Method) := Value.object <| [
  ("units",.array (m.units.map Value.str)),("sw",.array [.str Fire.gun]),("target",.str site)] ++
  (if m == .directed then [("directors",.array (m.directors.map Value.str))] else [])

def environment := Fire.environmentWith [
  (Fire.carrier,Fire.piece Fire.carrier "ru.447" "hex" "hex" "1J2"),
  (Fire.gun,Fire.gunPiece),
  (director,Fire.piece director "ru.L91" "hex" "hex" "1J2")]

def sight := typescript% "packages/rules/src/sk1/fire.ts" "firerLos"

def traceHooks := typescriptHooks% "packages/rules/src/sk1/terrain.ts"
  ["sk1.los.terrain","sk1.los.smoke","sk1.los.hindrance-per-range","sk1.los.hindrance-blocks-at-6"]

def scope : Option Scope := do
  let host : Scope := [("smoke58Counters",.external "smoke58Counters"),
    ("Math",.object [("min",.external "Math.min"),("max",.external "Math.max")])]
  (machine closed 64).bindings (host ++ (← Fire.scope))
    (typescriptBindings% "packages/rules/src/sk1/terrain.ts"
      ["SMOKE12","smoke12Counters","smokeGrenades","smokeIn"] ++
     typescriptBindings% "packages/rules/src/sk1/fire.ts" ["NO_LOS_DATA","firerLos"])

/-- The pixel sampler's return is a measured input. The rules registered
    for los.trace and the fire query are evaluated from the source. -/
def reads (clear : Bool) : Host
  | "smoke58Counters",[.undefined] => some (.array [])
  | "hex",[.str "1G6"] | "hex",[.str "1J2"] => some (.object [])
  | "los",[.str "1J2",.str "1G6",.object []] =>
    some (.object [("clear",.bool clear),("crossed",.array [])])
  | "distance",[.str "1J2",.str "1G6"] => some (.num (start.distance finish))
  | "unitsAt",[_,.str "1G6",.str "ru"] | "personnelAt",[_,.str "1G6",.str "ru"] => some (.array [])
  | "unitsAt",[_,.str "1G6",.str "ge"] => some (.array [.object [("id",.str defender)]])
  | "targetHexHindrance",[_,.str "1G6"] => some .undefined
  | "emptyObject",a => Fire.reads .repeatedGun "emptyObject" a
  | "swHeldBy",a => Fire.reads .repeatedGun "swHeldBy" a
  | _,_ => none

def empty := Fire.empty ++ ["smoke.losDrm","fire.los"]

def submission (m : Method) : Option Engine.Invocation := do
  Engine.invocation (reads true) (← scope) environment Fire.legality empty Fire.command {id := "d126"}
    [("type",.str "fire"),("decl",m.decl)]

def validate (m : Method) := (submission m).bind Engine.Invocation.validate

def visible (clear : Bool) (m : Method) : Option Value := do
  let result ← Query.evaluate (reads clear) (← scope) environment traceHooks empty sight [.str "1J2",m.decl]
  result.get (.str "clear")

def power (m : Method) : Option Value := do
  let names ← scope
  let shot ← Query.evaluate (reads true) names environment traceHooks empty Fire.makeAttack [m.decl,.str "prep",.str "ru"]
  Query.evaluate (reads true) names environment Fire.modifiers empty Fire.strength [shot]

set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option Elab.async false

private def passes (m : Method) : Bool :=
  match validate m, power m with
  | some .null, some (.num actual) => actual == m.fp
  | _,_ => false

private theorem passed (m : Method) (h : passes m = true) :
    validate m = some .null ∧ power m = some (.num m.fp) := by
  unfold passes at h
  generalize validate m = v, power m = p at *
  split at h
  · simp only [beq_iff_eq] at h
    rw [h]
    exact ⟨rfl,rfl⟩
  · contradiction

theorem approved (m : Method) : validate m = some .null ∧ power m = some (.num m.fp) := by
  apply passed
  cases m <;> decide +kernel

theorem proceeds (m : Method) :
    ∃ call, submission m = some call ∧ ∀ step auto, Engine.submit (submission m) step auto =
      ((step call.state call.action).bind (auto · "auto")).map Except.ok :=
  Engine.proceeds (i := submission m) (approved m).1

theorem trace (clear : Bool) (m : Method) : visible clear m = some (.bool clear) := by
  cases clear <;> cases m <;> rfl

def Clear (b : Boards.Board01.SightBoard) (m : Method) : Prop :=
  ∃ (s : Links.Start) (roll : Dice.Pair) (out : InfantryMorale.Record Nat), ∃ r,
    Destroy.Opening b Deployment.atG6 [] s ∧
    InfantryMorale.LegalPrep {} s.fire s.counters (fun _ => m.plan) s.past
      [.fire (.declare .first 1),.fire (.resolve ⟨1,roll⟩)] out ∧
    out.fire.reports = [(1,r)] ∧ r.effect ≠ .blocked

def ObservedClear (m : Method) : Prop :=
  validate m = some .null ∧ visible true m = some (.bool true) ∧ power m = some (.num m.fp)

theorem discrepancy {b : Boards.Board01.SightBoard} (read : evidence b = true)
    (matched : Card.boardMatches b = true) (m : Method) :
    ObservedClear m ∧ (∃ s, Destroy.Opening b Deployment.atG6 [] s ∧ Links.Legal s m.plan) ∧ ¬Clear b m := by
  obtain ⟨s,start⟩ := Deployment.g6 b matched
  refine ⟨⟨(approved m).1,trace true m,(approved m).2⟩,⟨s,start,may_declare start m⟩,?_⟩
  rintro ⟨_,_,_,_,initial,history,result,seen⟩
  obtain ⟨r,only,blocked⟩ := resolved read initial m history
  rw [only] at result
  cases result
  exact seen blocked

theorem unsound {b : Boards.Board01.SightBoard} (read : evidence b = true)
    (matched : Card.boardMatches b = true) : ¬Refinement.Sound ObservedClear (Clear b) := by
  obtain ⟨ok,_,no⟩ := discrepancy read matched .together
  exact fun sound => no (sound _ ok)

open Boards.Board01 in
theorem standard_discrepancy (m : Method) :
    ObservedClear m ∧ (∃ s, Destroy.Opening standard Deployment.atG6 [] s ∧ Links.Legal s m.plan) ∧
      ¬Clear standard m :=
  discrepancy standard_evidence Card.standard_matches m

open Boards.Board01 in
theorem standard_unsound : ¬Refinement.Sound ObservedClear (Clear standard) :=
  unsound standard_evidence Card.standard_matches

end OpenASL.SightLine
