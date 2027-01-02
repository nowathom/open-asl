import Refinement.TypeScript.FireDecision
import Refinement.TypeScript.PrepFire

namespace OpenASL.Fire
open Play FireDeclaration Compare

theorem decl_sources [DecidableEq α] {opts : MatchOptions} {fire : InfantryFire.Field shape}
    {units : InfantryMorale.Counters} {past : History (TurnHistory.Event α)}
    {plans : α → InfantryFire.Plan} {out : InfantryMorale.Record α}
    {side : Turn.PlayerTurn} {id : α}
    (ok : InfantryMorale.prep opts fire units plans past [.fire (.declare side id)] = some out) :
    ((plans id).sources.map Source.firingCounter).Nodup := by
  have copies := ((InfantryMorale.prep_iff ..).mp ok).1.2.2.2.sources.1
  simpa only [List.filterMap_cons, InfantryMorale.Event.fireAction, List.filterMap_nil,
    List.map_cons, List.map_nil, InfantryFire.Event.fire, declaredAttacks, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] using copies

private theorem bind_ok {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ t, x = .ok t ∧ f t = .ok y := by
  cases x with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

private theorem names {xs : List String} {f : String → Except String α} {ys : List α}
    (ok : xs.mapM f = .ok ys) (g : α → CounterId) (unique : (ys.map g).Nodup) : xs.Nodup := by
  let get := fun i => ((f i).toOption.map g).getD ⟨0⟩
  have projected : ys.map g = xs.map get := by
    clear unique
    induction xs generalizing ys with
    | nil =>
      rw [List.mapM_nil] at ok
      cases ok
      rfl
    | cons a xs ih =>
      rw [List.mapM_cons] at ok
      obtain ⟨x,hx,t⟩ := bind_ok ok
      obtain ⟨zs,tail,e⟩ := bind_ok t
      cases e
      rw [List.map_cons,List.map_cons,ih tail]
      simp [get,hx,Except.toOption]
  rw [projected] at unique
  exact (List.pairwise_map.mp unique).imp fun neq eq => neq (congrArg get eq)

theorem translated {items : Counters} {shot : Shot} {plan : InfantryFire.Plan}
    (decoded : shot.plan items = .ok plan)
    (unique : (plan.sources.map Source.firingCounter).Nodup) :
    shot.units.Nodup ∧ shot.sw.Nodup := by
  unfold Shot.plan at decoded
  obtain ⟨is,hi,t⟩ := bind_ok decoded
  obtain ⟨ws,hw,t⟩ := bind_ok t
  obtain ⟨target,_,t⟩ := bind_ok t
  obtain ⟨dirs,_,t⟩ := bind_ok t
  simp only [pure,Except.pure,Except.ok.injEq] at t
  subst plan
  rw [List.map_append] at unique
  exact ⟨names hi (fun i => i) (by simpa [List.map_map,Function.comp_def, Source.firingCounter]
    using (List.sublist_append_left _ _).nodup unique),
    names hw _ ((List.sublist_append_right _ _).nodup unique)⟩

/-- No renaming of counters, choice of board, or later continuation
    can make either duplicated source legal at declaration time. -/
theorem prefix_rejected [DecidableEq α] (opts : MatchOptions) (fire : InfantryFire.Field shape)
    (units : InfantryMorale.Counters) (past : History (TurnHistory.Event α))
    (plans : α → InfantryFire.Plan) (side : Turn.PlayerTurn) (id : α)
    {items : Counters} {shot : Shot} (decoded : shot.plan items = .ok (plans id))
    (twice : ¬shot.units.Nodup ∨ ¬shot.sw.Nodup) :
    InfantryMorale.prep opts fire units plans past [.fire (.declare side id)] = none := by
  cases h : InfantryMorale.prep opts fire units plans past [.fire (.declare side id)] with
  | none => rfl
  | some out =>
    obtain ⟨hu,hw⟩ := translated decoded (decl_sources h)
    exact (twice.elim (· hu) (· hw)).elim

theorem submitted_duplicate [DecidableEq α] (opts : MatchOptions) (fire : InfantryFire.Field shape)
    (units : InfantryMorale.Counters) (past : History (TurnHistory.Event α))
    (plans : α → InfantryFire.Plan) (side : Turn.PlayerTurn) (id : α)
    {items : Counters} {shot : Shot} (decoded : shot.plan items = .ok (plans id))
    (x : Example) (twice : x = .repeatedSquad ∨ x = .repeatedGun)
    (infantry : shot.units = x.units) (weapons : shot.sw = x.weapons) :
    (∃ call, submission x = some call ∧ ∀ step auto, Engine.submit (submission x) step auto =
      ((step call.state call.action).bind (auto · "auto")).map Except.ok) ∧
    power x = some (.num x.fp) ∧
    InfantryMorale.prep opts fire units plans past [.fire (.declare side id)] = none := by
  refine ⟨proceeds x,(approved x).2,prefix_rejected opts fire units past plans side id decoded ?_⟩
  rw [infantry,weapons]
  rcases twice with rfl | rfl <;> simp [Example.units,Example.weapons]

end OpenASL.Fire
