import Boards.Board01.Standard
import Boards.Board01Visibility
import Scenarios.SL1FireResults

namespace OpenASL.SightLine
open Play Boards.Board01 SL1 SightGeometry

def start : Hex := ⟨9,-2⟩
def finish : Hex := ⟨6,3⟩
def obstacle : Hex := ⟨7,2⟩
def originMark : Point := ⟨1012,258⟩
def targetMark : Point := ⟨676,708⟩

private def inside (r : Rectangle) :=
  r.left == 717 && r.right == 837 && r.bottom == 649 && r.top == 651

/-- Only the two printed endpoints and a single run in H5 are needed. -/
def evidence (b : SightBoard) : Bool :=
  let scene := b.scene Card.playable
  scene.marks start == some originMark && scene.marks finish == some targetMark &&
    scene.features.any fun f =>
      f.site == obstacle && (f.symbol matches .building .multiStory) && f.footprint.runs.any inside

theorem standard_evidence : evidence standard = true := by
  simp only [evidence, SightBoard.scene, SightBoard.marks, standard_ink]
  decide +kernel

private theorem hit {f : Footprint} (observed : f.runs.any inside = true) :
    Cuts originMark targetMark f := by
  obtain ⟨r,mem,matchRect⟩ := List.any_eq_true.mp observed
  simp only [inside,Bool.and_eq_true,beq_iff_eq] at matchRect
  obtain ⟨⟨⟨l,r'⟩,lo⟩,hi⟩ := matchRect
  refine ⟨r,mem,by decide,196,225,by decide,by decide,?_⟩
  rw [l,r',lo,hi]
  decide

theorem blocked (b : SightBoard) (read : evidence b = true) (fromFloor toFloor : Sight.Floor) :
    ¬b.Visible Card.playable ⟨start,fromFloor⟩ ⟨finish,toFloor⟩ := by
  simp only [evidence,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at read
  obtain ⟨⟨fromHere,toThere⟩,f,member,⟨site,high⟩,run⟩ := read
  rintro ⟨_,_,p,q,pHere,qThere,clear⟩
  have pOrigin : p = originMark := Option.some.inj (pHere.symm.trans fromHere)
  have qTarget : q = targetMark := Option.some.inj (qThere.symm.trans toThere)
  subst p q
  rcases clear with adjacent | avoid
  · exact (by decide : start.distance finish ≠ 1) adjacent
  have blocks : Blocks b.buildings ⟨start,fromFloor⟩ ⟨finish,toFloor⟩ f := by
    left
    cases symbol : f.symbol with
    | woods => simp [symbol] at high
    | building level =>
      cases level <;> first | exact Or.inl rfl | simp [symbol] at high
  exact avoid f member blocks (by rw [site]; exact (by decide : obstacle ≠ start))
    (by rw [site]; exact (by decide : obstacle ≠ finish))
    (hit (List.any_eq_true.mpr run))

theorem shot_blocked (b : SightBoard) (read : evidence b = true) (edition : RulesEdition)
    (field : InfantryFire.Field Footprint) (board : field.board = fireBoard b Card.playable)
    (state : Movement.State) (plan : InfantryFire.Plan)
    (target : plan.target = finish)
    (source : ∀ s ∈ plan.sources, state.position s.operator = some start)
    (rulings : InfantryFire.Rulings) (undisputed : SightRulings.lookup (plan.line start) rulings = none)
    (roll : Dice.Pair) (report : InfantryFire.Report Morale.Result)
    (resolved : InfantryFire.resolveShot edition field state plan rulings roll = some report) :
    report.effect = .blocked := by
  apply Classical.byContradiction
  intro applied
  obtain ⟨s,used,x,visible,pos,geom,clear⟩ :=
    InfantryFire.unblocked_requires_sighted_source edition field state plan rulings roll report resolved applied
  obtain rfl : x = start := Option.some.inj (pos.symm.trans (source s used))
  rw [undisputed] at clear
  change visible = true at clear
  rw [InfantryFire.Plan.geometry,board,target,clear,
      InfantryFire.Board.sight_without_barriers _ _ _ (no_barriers ..)] at geom
  exact blocked b read _ _ ((SightBoard.visible_iff ..).mp geom)

open InfantryFire

private theorem fresh (field : Field Footprint) (moved : Movement.State) (plan : Plan)
    (ctx : Penetration.Context Footprint) (prior : Penetration.Record)
    (empty : prior.lanes = []) :
    FireAttack.contribution field moved plan ctx prior = sourceContribution field moved plan ctx.rulings := by
  funext src
  cases h : sourceContribution field moved plan ctx.rulings src <;>
    simp [FireAttack.contribution,h,Penetration.Record.sight,empty]

theorem primary_blocked {b : SightBoard} (read : evidence b = true) {edition : RulesEdition}
    {field : Field Footprint} (board : field.board = fireBoard b Card.playable)
    {moved : Movement.State} {plan : Plan}
    (target : plan.target = finish)
    (source : ∀ s ∈ plan.sources, moved.position s.operator = some start)
    {ctx : Penetration.Context Footprint} {prior : Penetration.Record}
    (first : prior.lanes = []) (undisputed : SightRulings.lookup (plan.line start) ctx.rulings = none)
    {roll : Dice.Pair} {out : Readings}
    (shot : FireAttack.Primary edition false field moved plan ctx prior roll out) :
    out.common.effect = .blocked := by
  have actual := (FireAttack.primary_iff ..).mpr shot
  unfold FireAttack.primary at actual
  split at actual
  · cases actual; rfl
  · simp only [readingsDecision, fresh field moved plan ctx prior first] at actual
    have result : resolveShot edition field moved plan ctx.rulings roll = some out.common := by
      unfold resolveShot shotDecision
      rw [Option.map_eq_some']
      exact ⟨out,actual,rfl⟩
    exact shot_blocked b read edition field board moved plan target source ctx.rulings
      undisputed roll out.common result

end OpenASL.SightLine
