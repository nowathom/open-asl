import Refinement.TypeScript.Source
import Agreement
import Rules.Section10FireResolution
import Rules.CloseCombatTable

namespace OpenASL.Tables
open TypeScript Play

def source := typescriptBindings% "packages/content/src/slTables.ts"
  ["IFT_COLUMNS","IFT_ROWS","ift","CC_KILL","ccKill","SL_TABLES"]

def vm := machine closed 32

def tables : Option Value := do
  let scope ← vm.bindings [("SK1_TABLES",.object [])] source
  scope.lookup "SL_TABLES"

def read (name : String) (args : List Value) : Option Value := do
  let t ← tables
  method vm.apply t name args

def ift (column : Nat) (score : Int) : Option Value :=
  read "ift" [.num column,.num score]

def ccKill (label : String) : Option Value :=
  read "ccKill" [.str label]

def outcome : Morale.Result → Value
  | .noEffect => .object [("kind",.str "none")]
  | .kia => .object [("kind",.str "KIA")]
  | .morale 0 => .object [("kind",.str "NMC")]
  | .morale (n+1) => .object [("n",.num (n+1)),("kind",.str "MC")]

open FireResolution

def reportsAs (v : Option Value) (result : Morale.Result) : Bool :=
  match result,v with
  | .noEffect,some (.object [("kind",.str "none")]) => true
  | .kia,some (.object [("kind",.str "KIA")]) => true
  | .morale 0,some (.object [("kind",.str "NMC")]) => true
  | .morale (n+1),some (.object [("n",.num i),("kind",.str "MC")]) => decide (i = (n: Int) + 1)
  | _,_ => false

private theorem result_eq {v : Option Value} {r : Morale.Result} (h : reportsAs v r = true) :
    v = some (outcome r) := by
  unfold reportsAs at h
  split at h <;> first | rfl | contradiction | (simp at h; simp [h,outcome])

set_option maxHeartbeats 1500000 in
theorem printed_cells (r : Fin 15) (c : Fin 11) :
    ift fireColumns[c] (r.val + 1 : Nat) = some (outcome fireRows[r][c]) := by
  have cells : ∀ (i : Fin 15) (j : Fin 11), reportsAs
      (ift fireColumns[j] (i.val + 1 : Nat)) fireRows[i][j] = true := by decide +kernel
  exact result_eq (cells r c)

theorem low (score : Int) (col : Nat) (h : score < 2) :
    ift col score = some (outcome .kia) := by
  ts_rw (decide_eq_true h)
  rfl

def rows : Value := ((tables.bind (fun t => t.get (.str "ift"))).bind fun
  | .closure _ _ _ env => env.lookup "IFT_ROWS"
  | _ => none).getD .undefined

theorem absent (score : Int) (h : 15 ≤ score) : rows.get (.num (score-2)) = some .undefined := by
  have shape : ∃ xs : List Value, rows = .array xs ∧ xs.length = 13 := by
    exact ⟨_,rfl,rfl⟩
  obtain ⟨xs,he,hlen⟩ := shape
  rw [he,Value.get,if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem high (score : Int) (col : Nat) (h : 15 ≤ score) :
    ift col score = some (outcome .noEffect) := by
  have notlow : ¬score < 2 := by omega
  ts_rw (decide_eq_false notlow)
  ts_rw (absent score h)
  rfl

theorem ift_exact (col : Fin 11) (score : Int) :
    ift fireColumns[col] score = (fourthEdition.entry fireColumns[col] score).map outcome := by
  rw [fourthEdition_cell]
  change _ = some (outcome fireRows[printedRow score][col])
  have line := printedRow_iff score
  by_cases lo : score < 2
  · have first : printedRow score = 0 := Fin.ext (by change _ = 0; omega)
    have edge : ∀ c : Fin 11, fireRows[0][c] = .kia := by decide +kernel
    rw [low _ _ lo,first,show fireRows[(0 : Fin 15)][col] = .kia from edge col]
  by_cases hi : 15 ≤ score
  · have last : printedRow score = 14 := Fin.ext (by change _ = 14; omega)
    have edge : ∀ c : Fin 11, fireRows[14][c] = .noEffect := by decide +kernel
    rw [high _ _ hi,last,show fireRows[(14 : Fin 15)][col] = .noEffect from edge col]
  have h : ((printedRow score).val + 1 : Nat) = score := by omega
  exact (congrArg (ift fireColumns[col]) h.symm).trans (printed_cells (printedRow score) col)

theorem ift_sound (col : Fin 11) (score : Int) (v : Value)
    (accepted : ift fireColumns[col] score = some v) :
    ∃ r, fourthEdition.entry fireColumns[col] score = some r ∧ outcome r = v :=
  Option.map_eq_some'.mp ((ift_exact col score).symm.trans accepted)

theorem ift_complete (col : Fin 11) (score : Int) (r : Morale.Result)
    (required : fourthEdition.entry fireColumns[col] score = some r) :
    ift fireColumns[col] score = some (outcome r) := by
  rw [ift_exact,required]
  rfl

end OpenASL.Tables
