import Refinement.TypeScript.Contest
import Refinement.TypeScript.Selectors

namespace OpenASL.Contest
open TypeScript Play

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false

def functions := MoveStart.functions ++
  typescriptBindings% "packages/rules/src/common/location.ts" ["isGroundLoc","isAt"] ++
  typescriptBindings% "packages/rules/src/common/pieces.ts" ["otherSide","byId","isSwDef"] ++
  typescriptBindings% "packages/rules/src/sk1/status.ts" ["mmcRank","stackedOn","sw"] ++
  typescriptBindings% "packages/rules/src/sl/closeCombat.ts"
    ["WITH_SQUADS","MAX_LMGS","squadsAt","ledSquads","lmgFp"] ++
  typescriptBindings% "packages/rules/src/sk1/closeCombat.ts"
    ["CC_DECLARE","CC","ccState","ccUnits","skDefensiveGroup","defensiveGroup",
      "attackFp","defenseFp","ratio","ccOdds","declarationIllegal"]

def callbacks :=
  typescriptHooks% "packages/rules/src/sk1/closeCombat.ts" ["sk1.cc.pinned-half"] ++
  typescriptHooks% "packages/rules/src/sl/closeCombat.ts"
    ["sl.cc.leaderFree","sl.cc.leaders","sl.cc.alone","sl.cc.lmg",
     "sl.cc.leader.cc.attackFp","sl.cc.leader.cc.defenseFp"]

def registration :=
  typescript% "packages/rules/src/sk1/closeCombat.ts" "action:cc.declare:contract"

def guardId := "ru.9.0.ru.628.7"
def left := "ge.0.0.ge.467.1"
def right := "ge.0.0.ge.467.2"
def third := "ge.0.1.ge.467.1"
def leader := "ge.0.2.ge.L91.1"

def row (side id kind : String) (tags : Scope := []) : String × Value :=
  (id,.object [("id",.str id),("defId",.str kind),("side",.str side),
    ("loc",.object [("kind",.str "hex"),("hex",.str "1F5")]),("tags",.object tags)])

def ru := [row "ru" guardId "ru.628" [("moved",.bool true),("advancedInto",.str "1F5")]]
def ge := [row "ge" left "ge.467",row "ge" right "ge.467",row "ge" third "ge.467",
  row "ge" leader "ge.L91" [("slCcWithSquads",.bool true)]]

def lmg (id : String) : Value := .object [
  ("id",.str (id ++ ".sw1")),("defId",.str "ge.LMG"),("side",.str "ge"),
  ("loc",.object [("kind",.str "held"),("by",.str id)]),("tags",.object [])]

def lookup : Host
  | "personnelAt", [_,.str "1F5",.str "ru"] => some (.array (ru.map Prod.snd))
  | "personnelAt", [_,.str "1F5",.str "ge"] => some (.array (ge.map Prod.snd))
  | "swHeldBy", [_,.str id] => do
    guard ([left,right,third,guardId].contains id)
    return .array (if id == left || id == right then [lmg id] else [])
  | _, _ => none

def attack (user target : String) : Value :=
  .object [("attackers",.array [.str user]),("targets",.array [.str target])]

inductive Stage where
  | russian | afterPass | afterAttack
  deriving DecidableEq, Repr

def Stage.owner : Stage → String
  | .russian => "ru"
  | _ => "ge"

def Stage.request (s : Stage) : Engine.Request :=
  {kind := "ccDeclare",id := if s == .russian then "d183" else "d187", owner := s.owner, side := s.owner}

def Stage.declared : Stage → Scope
  | .russian => []
  | .afterPass => [("ru",.array [])]
  | .afterAttack => [("ru",.array [attack guardId third])]

def Stage.snapshot (s : Stage) : Option Value := do
  let step := if s == .russian then "simultaneous-attacker" else "simultaneous-defender"
  let combat := Value.object [("hex",.str "1F5"),("step",.str step),("attacked",.array []),
    ("declared",.object s.declared),("passed",.array []),("ambusher",.null),("pending",.array [])]
  let counters := Value.object [
    ("ru.628",.object [("kind",.str "squad"),("fp",.num 6)]),
    ("ge.467",.object [("kind",.str "squad"),("fp",.num 4)]),
    ("ge.L91",.object [("kind",.str "leader")]),
    ("ge.LMG",.object [("kind",.str "sw"),("type",.str "LMG"),("fp",.num 2)])]
  return .object [
    ("state",.object [("attacker",.str "ru"),("sides",.array [.str "ge",.str "ru"]),
      ("phase",.str "CCPh"),("ext",.object [("sk1.cc",combat)]),("pieces",.object (ge ++ ru))]),
    ("statics",.object [("tables",← Tables.tables),("counters",counters)]),
    ("query",.external "query")]

def scope := (machine closed 64).bindings
  [("personnelAt",.external "personnelAt"),("swHeldBy",.external "swHeldBy")] functions

def submission (s : Stage) (attacks : List Value) : Option Engine.Invocation := do
  Engine.invocation lookup (← scope) (← s.snapshot) callbacks ["cc.units","cc.across"]
    registration s.request [("type",.str "cc.declare"),("attacks",.array attacks)]

def validate (s : Stage) (attacks : List Value) := (submission s attacks).bind Engine.Invocation.validate

def declarations (first second : String) := [attack first guardId,attack second guardId]


inductive Pairing where
  | firstTwo | outside | lastTwo
  deriving Repr, DecidableEq

def Pairing.firers : Pairing → (Nat × String) × (Nat × String)
  | .firstTwo => ((1,left),(2,right))
  | .outside => ((1,left),(3,third))
  | .lastTwo => ((2,right),(3,third))

def Pairing.plan (p : Pairing) := [soviet,german p.firers.1.1,german p.firers.2.1]

def Pairing.encode (p : Pairing) (reverse : Bool) :=
  let (a,b) := p.firers
  if reverse then declarations b.2 a.2 else declarations a.2 b.2

def refusal := guardId ++ " may be attacked only once"

theorem passes :
    validate .russian [] = some .null ∧ validate .afterPass [] = some .null := by
  simp only [← MoveStart.null_iff]
  decide +kernel

theorem single :
    validate .russian [attack guardId third] = some .null ∧
    validate .afterAttack [attack third guardId] = some .null := by
  simp only [← MoveStart.null_iff]
  decide +kernel

theorem refused (p : Pairing) (reverse : Bool) :
    validate .afterAttack (p.encode reverse) = some (.str refusal) := by
  rw [← Engine.message_iff]
  cases p <;> cases reverse <;> decide +kernel

theorem throws (p : Pairing) (reverse : Bool)
    (step : Submission.Method) (auto : Submission.Automatic) :
    Engine.submit (submission .afterAttack (p.encode reverse)) step auto =
      some (.error (Submission.ruleError refusal)) :=
  Engine.rejected (i := submission .afterAttack (p.encode reverse))
    (refused p reverse) (by decide) step auto

theorem simultaneous (p : Pairing) : CloseCombat.Planned field p.plan := by
  cases p <;> decide +kernel

inductive Exchange where
  | decline
  | reciprocal
  | shared (p : Pairing)

def Exchange.plan : Exchange → List CloseCombat.Attack
  | .decline => []
  | .reciprocal => duel
  | .shared p => p.plan

def Permitted (e : Exchange) := CloseCombat.Planned field e.plan

/-- Each German attack has a singleton target and attacker. For two
    attacks, either ordering is an encoding of the same exchange. -/
def Approved : Exchange → Prop
  | .decline => validate .russian [] = some .null ∧ validate .afterPass [] = some .null
  | .reciprocal => validate .russian [attack guardId third] = some .null ∧
      validate .afterAttack [attack third guardId] = some .null
  | .shared p => validate .russian [attack guardId third] = some .null ∧
      ∃ reverse, validate .afterAttack (p.encode reverse) = some .null

theorem agreed : Approved .reciprocal ∧ Permitted .reciprocal := ⟨single,reciprocal⟩

theorem unsound : ¬Refinement.Sound Approved Permitted :=
  fun sound => must_fight (sound .decline passes)

theorem missing (p : Pairing) : Permitted (.shared p) ∧ ¬Approved (.shared p) := by
  refine ⟨simultaneous p,?_⟩
  rintro ⟨_,rev,ok⟩
  rw [refused p rev] at ok
  cases ok

theorem incomplete : ¬Refinement.Complete Approved Permitted :=
  fun complete => (missing .firstTwo).2 (complete _ (missing .firstTwo).1)

end OpenASL.Contest
