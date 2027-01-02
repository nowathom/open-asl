import Refinement.TypeScript.MoveStart

namespace OpenASL.Destroy
open TypeScript Play SL1

def weapon := "ru.6.0.ru.447.1.sw1"
def holder := "ru.6.0.ru.447.1"

def declarations := MoveStart.functions ++
  typescriptBindings% "packages/rules/src/common/pieces.ts" ["isSwDef"] ++
  typescriptBindings% "packages/rules/src/sk1/status.ts" ["sw"] ++
  typescriptBindings% "packages/rules/src/sk1/firePhases.ts" ["swDestroyIllegal"] ++
  typescriptBindings% "packages/rules/src/sl/rally.ts" ["DESTROY_PHASES"]

def callbacks := typescriptHooks% "packages/rules/src/sl/rally.ts" ["sl.sw.destroy"]

def check := typescript% "packages/rules/src/sk1/firePhases.ts" "action:sw.destroy:contract"

def environment (phase : String) : Value :=
  let gun := Value.object [("id",.str weapon),("side",.str "ru"),("defId",.str "ru.MMG"),
    ("loc",.object [("kind",.str "held"),("by",.str holder)]),("tags",.object [])]
  let unit := Value.object [("id",.str holder),("side",.str "ru"),("defId",.str "ru.447"),
    ("loc",.object [("kind",.str "hex"),("hex",.str "1J2")]),("tags",.object [("force",.num 6)])]
  .object [
    ("state",.object [("attacker",.str "ru"),("phase",.str phase),("ext",.object []),
      ("pieces",.object [(weapon,gun),(holder,unit)]),("hexMarkers",.object [])]),
    ("statics",.object [("scenario",.object [("ruleset",.str "squad-leader")]),
      ("counters",.object [("ru.MMG",.object [("kind",.str "sw")]),
        ("ru.447",.object [("kind",.str "squad")])])]),
    ("query",.external "query")]

def command (phase : String) : Option Engine.Invocation := do
  let scope ← (machine closed 64).bindings [] declarations
  Engine.invocation closed scope (environment phase) callbacks [] check {id := "d118"}
    [("type",.str "sw.destroy"),("sw",.str weapon)]

def validate (phase : String) := (command phase).bind Engine.Invocation.validate

def refusal := "Support weapons are destroyed in your own player turn (SL 17.8)"

theorem refused : validate "RPh" = some (.str refusal) := by
  rw [← Engine.message_iff]
  decide +kernel

theorem throws (step : Submission.Method) (auto : Submission.Automatic) :
    Engine.submit (command "RPh") step auto = some (.error (Submission.ruleError refusal)) :=
  Engine.rejected (i := command "RPh") refused (by decide) step auto

def request := UnitOrder.destroy ⟨34⟩ ⟨35⟩
def order := RallyPhase.Event.order .first request

def Opening (board : Boards.Board01.SightBoard) (p : Setup.Log Turn.PlayerTurn)
    (rs : List RallyPhase.Event) (out : AfterRally Boards.Board01.Footprint Nat) :=
  LegalAfterRally {} [1] (Card.opening .squadLeaderFourth board) p
    (fireBoard board Card.playable) Card.data rs out

def j2 : Hex := ⟨9,-2⟩

theorem at_j2 {board p before} (quiet : Opening board p [] before)
    (id : CounterId) (member : id = ⟨34⟩ ∨ id = ⟨35⟩) :
    Setup.position p id = some j2 := by
  obtain ⟨setup,all,_⟩ := quiet
  let d := Card.setup .squadLeaderFourth
  have complete : Setup.checkComplete d p = true :=
    (Setup.checkComplete_iff ..).mpr ⟨((valid_setup_iff ..).mp setup).2,all⟩
  have registered : ∃ c ∈ (Card.roster .squadLeaderFourth).counters, c.id = id := by
    rcases member with rfl | rfl <;> decide +kernel
  obtain ⟨c,mem,rfl⟩ := registered
  have assigned : d.assignment c.id = some ⟨1,.first,.area (Card.Home.j2.sites.contains ·)⟩ := by
    rcases member with h | h <;> rw [h] <;> rfl
  obtain ⟨h,actual,inside⟩ := Setup.completed_area_at d p c mem assigned complete
  have only : Card.Home.j2.sites = [j2] := by decide +kernel
  simp [only] at inside
  exact inside ▸ actual

/-- Replace a quiet opening Rally by a single equipment order. No
    assumption about subsequent fire or the outcome of the game is needed. -/
theorem permitted (board : Boards.Board01.SightBoard) (p : Setup.Log Turn.PlayerTurn)
    {before} (quiet : Opening board p [] before) :
    ∃ after, Opening board p [order] after ∧ after.weapon ⟨35⟩ = some .eliminated ∧
      after.fire.movement.position ⟨35⟩ = none ∧ after.fire.movement.position ⟨34⟩ = Setup.position p ⟨34⟩ := by
  have squad := at_j2 quiet ⟨34⟩ (.inl rfl)
  have gun := at_j2 quiet ⟨35⟩ (.inr rfl)
  obtain ⟨setup,all,stack,marks,_,⟨start,checked,phase,_⟩,_⟩ := quiet
  refine ⟨_,⟨setup,all,stack,marks,_,⟨start,checked,phase,
    .cons ⟨_,⟨rfl,rfl,Or.inl rfl,?_,rfl⟩,rfl⟩ (.nil _)⟩,rfl,rfl⟩,rfl,rfl,rfl⟩
  refine ⟨?_,rfl,?_,j2,squad,rfl,gun,?_,?_⟩
  · change ∃ c ∈ (Card.roster .squadLeaderFourth).counters,
      c.id = ⟨34⟩ ∧ c.profile.owner = .first ∧ c.profile.kind.isInfantry = true
    decide +kernel
  · change (Setup.position p ⟨34⟩).any _ = false
    rw [squad]
    rfl
  · change ∃ c ∈ (Card.roster .squadLeaderFourth).counters,
      c.id = ⟨35⟩ ∧ c.profile.kind.isInfantry = false
    decide +kernel
  · intro h
    contradiction

/-- The order has to be represented by its command in this phase.
    Even ranging over all possible step and auto-resolution methods
    cannot produce a normal return from this submission. -/
theorem incomplete {board p before} (quiet : Opening board p [] before)
    {accepts : List RallyPhase.Event → Prop}
    (encoding : accepts [order] → ∃ step auto result,
      Engine.submit (command "RPh") step auto = some (.ok result)) :
    ¬Refinement.Complete accepts (fun rs => ∃ out, Opening board p rs out) := by
  intro complete
  obtain ⟨out,legal,_⟩ := permitted board p quiet
  obtain ⟨step,auto,_,normal⟩ := encoding (complete _ ⟨out,legal⟩)
  rw [throws step auto] at normal
  cases normal

end OpenASL.Destroy
