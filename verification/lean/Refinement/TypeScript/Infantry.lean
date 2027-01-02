import Refinement.TypeScript.Selectors

namespace OpenASL.Tables
open TypeScript Play FireResolution

def heading : Option Nat → Value
  | none => .null
  | some col => .num col

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
/-- At each comparison branch on affordability, discharge impossible
    sequences by arithmetic and reduce the actual loop along that path. -/
theorem threshold (n d : Nat) :
    choose n d = some (heading (([1,2,4,6,8,12,16,20,24,30,36].filter
      fun a => decide (a * (d+1) ≤ n)).max?)) := by
  all_goals by_cases h1 : 1 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h1) | ts_rw (decide_eq_false h1)
  all_goals by_cases h2 : 2 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h2) | ts_rw (decide_eq_false h2)
  all_goals by_cases h4 : 4 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h4) | ts_rw (decide_eq_false h4)
  all_goals by_cases h6 : 6 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h6) | ts_rw (decide_eq_false h6)
  all_goals by_cases h8 : 8 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h8) | ts_rw (decide_eq_false h8)
  all_goals by_cases h12 : 12 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h12) | ts_rw (decide_eq_false h12)
  all_goals by_cases h16 : 16 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h16) | ts_rw (decide_eq_false h16)
  all_goals by_cases h20 : 20 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h20) | ts_rw (decide_eq_false h20)
  all_goals by_cases h24 : 24 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h24) | ts_rw (decide_eq_false h24)
  all_goals by_cases h30 : 30 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h30) | ts_rw (decide_eq_false h30)
  all_goals by_cases h36 : 36 * (d+1) ≤ n <;>
    first | omega | ts_rw (decide_eq_true h36) | ts_rw (decide_eq_false h36)
  all_goals
    simp only [Nat.one_mul] at h1
    conv => rhs; simp [List.filter_cons, *]
    rfl

def selectPower (p : Firepower.Factors) := choose p.numerator (p.denominator - 1)

theorem column_exact (p : Firepower.Factors) :
    selectPower p = some (heading (column fourthEdition.columns p)) := by
  have pos : 0 < p.denominator := Nat.pow_pos (by decide)
  unfold selectPower
  rw [threshold,Nat.sub_add_cancel pos]
  rfl

/-- No applicable column is a supported result. Failure to interpret
    a function, or an unexpected return type, is a different outcome. -/
def lookupPower (p : Firepower.Factors) (score : Int) : Option (Option Value) := do
  match ← selectPower p with
  | .null => return none
  | .num (.ofNat col) => return some (← ift col score)
  | _ => none

theorem resolve_exact (parts : List Firepower.Factors) (roll : Dice.Pair) (modifier : Int) :
    lookupPower (Firepower.total parts) (roll.sum + modifier) =
      some ((resolve fourthEdition parts roll modifier).map outcome) := by
  unfold lookupPower resolve
  rw [column_exact]
  cases h : column fourthEdition.columns (Firepower.total parts) with
  | none => rfl
  | some col =>
    obtain ⟨mem,_,_⟩ := (column_iff ..).mp h
    obtain ⟨i,hi,atIndex⟩ := List.getElem_of_mem mem
    let j : Fin 11 := ⟨i,by simpa [fourthEdition] using hi⟩
    have inTable : fireColumns[j] = col := atIndex
    rw [← inTable]
    change (ift fireColumns[j] (roll.sum + modifier)).bind (fun v => some (some v)) =
      some ((fourthEdition.entry fireColumns[j] (roll.sum + modifier)).map outcome)
    rw [ift_exact,fourthEdition_cell]
    rfl

theorem resolve_sound (parts : List Firepower.Factors) (roll : Dice.Pair) (modifier : Int)
    {v : Option Value} (h : lookupPower (Firepower.total parts) (roll.sum + modifier) = some v) :
    (resolve fourthEdition parts roll modifier).map outcome = v :=
  Option.some.inj ((resolve_exact ..).symm.trans h)

theorem resolve_complete (parts : List Firepower.Factors) (roll : Dice.Pair) (modifier : Int)
    {r : Option Morale.Result} (h : resolve fourthEdition parts roll modifier = r) :
    lookupPower (Firepower.total parts) (roll.sum + modifier) = some (r.map outcome) := by
  rw [resolve_exact,h]

end OpenASL.Tables
