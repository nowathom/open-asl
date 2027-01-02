import Refinement.TypeScript.MoveStart

namespace OpenASL.Victory
open TypeScript Play SL1

/-- IDs in the observed map index. The runtime decoder checks the full
    footprint of every scoring building, independently of these keys. -/
def key : Card.Home → String
  | .f5 => "1-B7" | .k5 => "1-B13" | .i7 => "1-B11" | .m7 => "1-B16" | .m9 => "1-B20"
  | .n4 => "1-B19" | .j2 => "1-B12" | .m2 => "1-B17" | .n2 => "1-B21" | .f3 => "1-B5"

def objectives := Card.Home.objectives .second ++ Card.Home.objectives .first

def index := Value.object (Card.Home.all.flatMap fun home =>
  home.names.map fun h => ("1" ++ h,.object [("buildingId",.str (key home))]))

private def mapRead : Host
  | "boardHexes",[.str "1"] => some index
  | "fromA",[.array []] => some (.array [])
  | _,_ => none

def sources :=
  typescriptBindings% "packages/content/src/scenarios/areas.ts" ["buildingAt"] ++
  typescriptBindings% "packages/content/src/scenarios/classic/asl-classic-a.ts"
    ["A_GERMAN_BUILDINGS","A_RUSSIAN_STONE_BUILDINGS"]

def card := typescript% "packages/content/src/scenarios/squadLeader.ts" "SQUAD_LEADER_1"

/-- Victory and the end clock read no forces from this object. The
    runtime roster is matched separately against all 53 card entries. -/
def scenario : Option Value := do
  let vm := machine mapRead 48
  let names ← vm.bindings [("boardHexes",.external "boardHexes"),("fromA",.external "fromA"),
    ("A_GE_FORCES",.array []),("A_RU_FORCES",.array [])] sources
  vm.eval names card

def checks := typescriptBindings% "packages/rules/src/sk1/scenario.ts"
  ["atEndOfTurn","atEndOfPhase","achieved","judge","victoryResult","evaluateVictory"]

def hook := typescriptHooks% "packages/rules/src/sk1/scenario.ts" ["sk1.vc.winner"]

def squadRatio := typescript% "packages/rules/src/sk1/vcKinds.ts" "squadRatioMet"

def tallyHost (taken lost ru ge : Nat) : Host
  | "controlState",[_] => some (.object [])
  | "buildings",[_,_] => some (.object [("taken",.num taken),("lost",.num lost)])
  | "troops",[_,_] => some (.object [("mine",.num ru),("theirs",.num ge)])
  | _,_ => none

def tallyScope : Option Scope := do
  let host := [("controlState",Value.external "controlState"),
    ("controlSwingTally",.external "buildings"),("squadRatioTally",.external "troops")]
  (machine closed 64).bindings host
    (typescriptBindings% "packages/rules/src/common/pieces.ts" ["statics"] ++
      [("squadRatioMet",squadRatio)] ++ checks)

def victory (t l r g : Nat) : Option Value := do
  let env := Value.object [("statics",.object [("scenario",← scenario)])]
  let names ← tallyScope
  Query.run (machine (tallyHost t l r g) 112) names env
    (.object [("reason",.str "end of game")]) .null (← hook.mapM Query.hook)

def side : Turn.PlayerTurn → String
  | .first => "ru" | .second => "ge"

set_option maxHeartbeats 8200000
set_option maxRecDepth 8192
set_option Elab.async false

theorem score_exact (t l r g : Nat) :
    victory t l r g = some (.str (side (Card.score t l r g))) := by
  by_cases buildings : 2 ≤ (t : Int) - l
  · ts_rw (decide_eq_true buildings)
    have h : Card.score t l r g = .first := (Card.score_iff ..).mpr (.inl (by omega))
    rw [h]
    rfl
  · ts_rw (decide_eq_false buildings)
    by_cases survivors : 0 < (r : Int)
    · ts_rw (decide_eq_true survivors)
      by_cases advantage : 3 * (g : Int) ≤ r
      · ts_rw (decide_eq_true advantage)
        have h : Card.score t l r g = .first := (Card.score_iff ..).mpr (.inr (by omega))
        rw [h]
        rfl
      · ts_rw (decide_eq_false advantage)
        have h : Card.score t l r g = .second := by
          simp [Card.score]
          omega
        rw [h]
        rfl
    · obtain rfl : r = 0 := by omega
      have h : Card.score t l 0 g = .second := by
        simp [Card.score]
        omega
      rw [h]
      rfl

/-- End-of-game query on the exact counts from the history. -/
def Award (s : PlayerTurn.Boundary α) (w : Turn.PlayerTurn) : Prop :=
  victory (Card.taken s .first) (Card.taken s .second)
    (Card.unbrokenSquads s .first) (Card.unbrokenSquads s .second) = some (.str (side w))

theorem award_iff (s : PlayerTurn.Boundary α) (w : Turn.PlayerTurn) :
    Award s w ↔ Card.Verdict Card.playerTurns s (some w) := by
  rw [← Card.adjudicate_iff _ _ _ (Nat.le_refl _), Card.adjudicate, Award, score_exact]
  change some (Value.str (side (Card.victor s))) = some (.str (side w)) ↔ _
  cases Card.victor s <;> cases w <;> simp [side]

theorem all_endings [DecidableEq α] {approvals : MatchOptions.Confirmations}
    {board : Boards.Board01.SightBoard} {first : PlayerTurn.Journal α}
    {later : List (PlayerTurn.TurnLog α)} {result : Card.Result α}
    (complete : later.length + 1 = Card.playerTurns)
    (ok : Card.replay approvals board first later = some result) :
    ∃ w, result.winner = some w ∧ Award result.state w := by
  obtain ⟨_,_,_,_,_,_,v⟩ := (Card.replay_iff ..).mp ok
  rw [complete] at v
  have final := (Card.adjudicate_iff _ _ _ (Nat.le_refl _)).mpr v
  refine ⟨Card.victor result.state, ?_, ?_⟩
  · simpa [Card.adjudicate] using final.symm
  · rw [award_iff, ← Card.adjudicate_iff _ _ _ (Nat.le_refl _)]
    simp [Card.adjudicate]

end OpenASL.Victory
