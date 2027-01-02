import Refinement.TypeScript.CloseCombat
import Scenarios.SL1CloseCombat

namespace OpenASL.Tables.Close

open TypeScript Play Play.CloseCombat

def applied := typescript% "packages/rules/src/sk1/closeCombat.ts" "applyAttack"
def procedures := typescript% "packages/rules/src/sk1/closeCombat.ts" "CCP"
def squadLeader := typescript% "packages/rules/src/sl/closeCombat.ts" "procedure:CCP.applyOutcome"

/-- The selected subexpressions are the score and the call on the common
    modifier path. Target filtering and per-target modifiers are separate. -/
private def sharedRoll : Option (Tree × Tree) := do
  let .node .lambda _ [_,.node .block _ body] := applied | none
  let [_,_,_,_,_,_,.node .bind _ [.node .ref "final" [],score],
    .node .branch _ [.node .get _ [.node .ref "plan" [],.node .str "targetDrm" []],_,.node .block _ []],
    .node .bind _ [.node .ref "result" [],call],_,_] := body | none
  return (score,call)

private def collect : Host
  | "apply", [_,out] => some out
  | _,_ => none

private def proc : Host
  | "proc", [.str "sk1.cc.applyOutcome"] => some (.external "apply")
  | name,args => collect name args

/-- Observe the arguments that reach the procedure boundary, before any
    mutation of counters. -/
def packet (side : String) (plan : Scope) (score modifier kill : Int) (targets : List String) : Option Value := do
  let vm := machine proc 24
  let (total,call) ← sharedRoll
  let ctx := Value.object [("proc",.external "proc")]
  let final ← vm.eval [("roll",.object [("total",.num score)]),("drm",.num modifier)] total
  vm.eval [("CCP",← vm.eval [] procedures),("ctx",ctx),("side",.str side),
    ("plan",.object plan),("final",final),("kill",.num kill),("targets",.array (targets.map .str))] call

def casualties (out : Value) : Option (Value × Value) := do
  let vm := machine collect 32
  let apply ← vm.run [] squadLeader [.external "apply"]
  let downstream ← vm.apply apply [.object [],out]
  return (← downstream.get (.str "killed"),← downstream.get (.str "reduced"))

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option Elab.async false

private def decided (side : String) (plan : Scope) (kill : Int) (dead reduced : List String) : Value :=
  .object [("perTarget",.bool false),("reduced",.array (reduced.map .str)),
    ("killed",.array (dead.map .str)),("kill",.num kill),("plan",.object plan),("side",.str side)]

private theorem packet_eq (side : String) (plan : Scope) (score modifier kill : Int) (xs : List String) :
    packet side plan score modifier kill xs =
      some (decided side plan kill (if score + modifier < kill then xs else [])
        (if score + modifier = kill then xs else [])) := by
  have yes (b : Bool) (h : b = true) :
      (if b then Tree.node .ref "targets" [] else .node .array "" []) = .node .ref "targets" [] :=
    if_pos h
  have no (b : Bool) (h : b = false) :
      (if b then Tree.node .ref "targets" [] else .node .array "" []) = .node .array "" [] :=
    if_neg (by simp [h])
  by_cases lt : score + modifier < kill
  · have eq : score + modifier ≠ kill := by omega
    rw [if_pos lt,if_neg eq]
    ts_rw (yes _ (decide_eq_true lt))
    ts_rw (no (score + modifier == kill) (by simp [eq]))
    rfl
  · by_cases eq : score + modifier = kill
    · rw [if_neg lt,if_pos eq]
      ts_rw (no _ (decide_eq_false lt))
      ts_rw (yes _ (beq_iff_eq.mpr eq))
      rfl
    · rw [if_neg lt,if_neg eq]
      ts_rw (no _ (decide_eq_false lt))
      ts_rw (no (score + modifier == kill) (by simp [eq]))
      rfl

private theorem casualties_eq (side : String) (plan : Scope) (k : Int) (dead reduced : List String)
    (ok : ∀ id ∈ dead ++ reduced, asciiName id = true) :
    casualties (decided side plan k dead reduced) =
      some (.array ((sortedNames (dead ++ reduced)).map .str),.array []) := by
  have join : dead.map Value.str ++ (reduced.map Value.str ++ []) =
      (dead ++ reduced).map Value.str := by simp
  ts_rw join
  ts_rw (sort_names (machine collect 26).apply _ ok)
  rfl

def outcome (side : String) (plan : Scope) (raw drm threshold : Int) (ids : List String) :=
  (packet side plan raw drm threshold ids).bind casualties

def lossesFor (ids : List String) : Value × Value := (.array ((sortedNames ids).map .str),.array [])

/-- Shared modifier, after the engine has selected the surviving targets.
    The second array holds reductions sent to the next procedure. -/
theorem outcome_exact (side : String) (plan : Scope) (raw drm kill : Int) (ids : List String)
    (ok : ∀ i ∈ ids, asciiName i = true) :
    outcome side plan raw drm kill ids =
      some (lossesFor (if raw + drm ≤ kill then ids else [])) := by
  have join : (if raw + drm < kill then ids else []) ++
      (if raw + drm = kill then ids else []) = (if raw + drm ≤ kill then ids else []) := by
    split <;> split <;> split <;> first | simp | omega
    all_goals omega
  unfold outcome
  rw [packet_eq, Option.some_bind, casualties_eq, join]
  · rfl
  · rw [join]
    split
    · exact ok
    · simp

theorem lossesFor_perm (ids : List String) :
    ∃ lost : List String, lossesFor ids = (.array (lost.map .str),.array []) ∧ lost.Perm ids :=
  ⟨_,rfl,sortedNames_perm _⟩

/-- The arithmetic and shared-roll path at the input of the casualty procedure.
    The attack strength, surviving targets and leadership modifier are
    supplied by the Lean history. The caller maps public counter identities. -/
def applyChart (name : CounterId → String) (f : Field) (a : Attack) (roll : Dice.Pair) :
    Option (Value × Value) := do
  let (p,d) ← a.powers f
  let score ← a.modified f roll
  let k ← killNumber p d
  let side := if a.side == .first then "ru" else "ge"
  outcome side [] roll.sum (score - roll.sum) k (a.targets.map name)

theorem apply_exact (name : CounterId → String) (names : ∀ i, asciiName (name i) = true)
    {f : Field} (stock : f.face = SL1.Card.data.face)
    {a : Attack} (eligible : a.eligible f = true) (roll : Dice.Pair) :
    applyChart name f a roll =
      (a.losses fourthEdition f roll).map (fun ids => lossesFor (ids.map name)) := by
  have ids : ∀ i ∈ a.targets.map name, asciiName i = true := by
    intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact names j
  cases pow : a.powers f with
  | none => simp [applyChart,Attack.losses,pow]
  | some pair =>
    obtain ⟨p,d⟩ := pair
    obtain ⟨positive,defense,bound⟩ := SL1.Card.combat_strengths stock eligible pow
    have cutoff := threshold p defense (by omega)
    cases score : a.modified f roll with
    | none =>
      have failed : a.losses fourthEdition f roll = none := by
        cases h : a.losses fourthEdition f roll with
        | none => rfl
        | some x =>
          obtain ⟨_,_,_,_,impossible,_⟩ := (Attack.losses_iff ..).mp h
          rw [score] at impossible
          contradiction
      simp [applyChart,pow,score,failed]
    | some n =>
      have determined := (Attack.losses_iff fourthEdition f a roll
        (if fourthEdition.kill p d n then a.targets else [])).mpr ⟨p,d,n,pow,score,rfl⟩
      simp only [applyChart,pow,score,cutoff,bind,Option.some_bind,determined,Option.map_some]
      rw [outcome_exact _ _ _ _ _ _ ids]
      have same : (roll.sum : Int) + (n - roll.sum) = n := by omega
      simp [same, OddsTable.kill,positive,defense,apply_ite (List.map name)]

/-- Group losses by declaration. A packet per roll preserves the difference
    between firing twice at the same target and grouping the attackers. -/
def dispatched (name : CounterId → String) (f : Field) (attacks : List Attack) (pairs : List Dice.Pair) :=
  (attacks.zip pairs).mapM fun (a,r) => applyChart name f a r

theorem dispatch_all (name : CounterId → String) (names : ∀ i, asciiName (name i) = true)
    {f : Field} (stock : f.face = SL1.Card.data.face)
    {attacks : List Attack} {pairs : List Dice.Pair} {losses : List CounterId}
    (eligible : ∀ a ∈ attacks, Attack.eligible f a = true)
    (resolved : Rolled fourthEdition f attacks pairs losses) :
    attacks.length = pairs.length ∧ ∃ groups : List (List CounterId),
      groups.length = attacks.length ∧ groups.flatten = losses ∧
      dispatched name f attacks pairs = some (groups.map fun g => lossesFor (g.map name)) := by
  induction resolved with
  | done => exact ⟨rfl,[],rfl,rfl,rfl⟩
  | @next casualties rest later remaining a pair killed _ ih =>
    obtain ⟨count,gs,groups,all,prior⟩ := ih (fun a ha => eligible a (List.mem_cons_of_mem _ ha))
    refine ⟨by simp [count],casualties :: gs,by simp [groups],by simp [all],?_⟩
    have result := apply_exact name names stock (eligible a List.mem_cons_self) pair
    unfold dispatched at prior ⊢
    simp only [List.zip_cons_cons,List.mapM_cons,result,killed,prior]
    rfl

theorem every_roll (name : CounterId → String) (names : ∀ i, asciiName (name i) = true)
    [DecidableEq α] {approvals : MatchOptions.Confirmations} {board : Boards.Board01.SightBoard}
    {first : SL1.PlayerTurn.Journal α} {later : List (SL1.PlayerTurn.TurnLog α)}
    {result : SL1.Card.Result α} (ok : SL1.Card.replay approvals board first later = some result)
    {log : SL1.PlayerTurn.TurnLog α} (turn : log ∈ first.turn :: later) :
    ∃ (f : Field) (attacks : List Attack) (pairs : List Dice.Pair) (groups : List (List CounterId)),
      f.face = SL1.Card.data.face ∧
      log.ending.combat = attacks.map Event.designate ++ .seal :: pairs.map Event.roll ∧
      Planned f attacks ∧ Rolled fourthEdition f attacks pairs groups.flatten ∧
      attacks.length = pairs.length ∧ groups.length = attacks.length ∧
      dispatched name f attacks pairs = some (groups.map fun g => lossesFor (g.map name)) := by
  obtain ⟨_,choice,_,all⟩ := SL1.Card.every_combat ok
  obtain ⟨f,attacks,pairs,losses,stock,journal,planned,rolled⟩ := all log turn
  have fourth : choice.edition.tables.closeCombat = fourthEdition := by cases choice.edition; rfl
  rw [fourth] at rolled
  obtain ⟨count,groups,n,rfl,observed⟩ := dispatch_all name names stock planned.1 rolled
  exact ⟨f,attacks,pairs,groups,stock,journal,planned,rolled,count,n,observed⟩

end OpenASL.Tables.Close
