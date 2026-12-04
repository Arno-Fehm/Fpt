import Fpt.References.MilneConstant.ThetaNormalizedPullback

/-! Changing the covering scheme in a normalized overlap comparison,
before imposing the descent equations. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData' Opposite

universe u v u' v'
noncomputable section
set_option quotPrecheck false

variable {C : Type u} [Category.{v} C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
  {X Y X' Y' : C}
  (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
  (square : a ≫ f = f' ≫ b)
  (s : ChosenPullback f f) (s' : ChosenPullback f' f')
  (L : F.obj (.mk (op X)))
  (e : (F.map s.p₁.op.toLoc).toFunctor.obj L ⟶ (F.map s.p₂.op.toLoc).toFunctor.obj L)

local notation "S" => (F.map a.op.toLoc).toFunctor.obj L
local notation "transition[" w "," j "," l ";" hj "," hl "]" =>
  pullHom' (F := F) (f := fun _ : Unit => f) (sq := fun _ _ => s)
    (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e)
    w (i₁ := ()) (i₂ := ()) j l hj hl

/-- In the changed covering scheme, compare the two pulls by first
identifying them with the pulls along the composites to the old cover. -/
def relativeOverlapTransition {Z : C} (w : Z ⟶ Y') (j l : Z ⟶ X')
    (hj : j ≫ f' = w) (hl : l ≫ f' = w) :
    (F.map j.op.toLoc).toFunctor.obj S ⟶ (F.map l.op.toLoc).toFunctor.obj S :=
  (F.mapComp a.op.toLoc j.op.toLoc).inv.toNatTrans.app L ≫
    transition[w ≫ b, j ≫ a, l ≫ a;
      (by rw [Category.assoc, square, ← Category.assoc, hj]),
      (by rw [Category.assoc, square, ← Category.assoc, hl])] ≫
    (F.mapComp a.op.toLoc l.op.toLoc).hom.toNatTrans.app L

set_option backward.isDefEq.respectTransparency false in
/-- Compute the changed transition using specified composites to the base
and to the original covering scheme. -/
theorem relativeOverlapTransition_eq {Z : C} (w : Z ⟶ Y') (j l : Z ⟶ X')
    (hj : j ≫ f' = w) (hl : l ≫ f' = w)
    (q : Z ⟶ Y) (ja la : Z ⟶ X)
    (hq : w ≫ b = q) (hja : j ≫ a = ja) (hla : l ≫ a = la) :
    relativeOverlapTransition F f f' a b square s L e w j l hj hl =
      (F.mapComp' a.op.toLoc j.op.toLoc ja.op.toLoc (by rw [← hja]; rfl)).inv.toNatTrans.app L ≫
      transition[q, ja, la;
        (by rw [← hq, ← hja, Category.assoc, square, ← Category.assoc, hj]),
        (by rw [← hq, ← hla, Category.assoc, square, ← Category.assoc, hl])] ≫
      (F.mapComp' a.op.toLoc l.op.toLoc la.op.toLoc (by rw [← hla]; rfl)).hom.toNatTrans.app L := by
  subst hq hja hla
  simp [relativeOverlapTransition, mapComp'_eq_mapComp]

set_option backward.isDefEq.respectTransparency false in
/-- The changed overlap transition is compatible with restriction to
any chart, without assuming the unit and composition equations. -/
theorem relativeOverlapTransition_naturality {Z W : C} (v : W ⟶ Z)
    (w : Z ⟶ Y') (w' : W ⟶ Y') (hw : v ≫ w = w')
    (j l : Z ⟶ X') (hj : j ≫ f' = w) (hl : l ≫ f' = w)
    (j' l' : W ⟶ X') (hj' : v ≫ j = j') (hl' : v ≫ l = l') :
    pullHom (relativeOverlapTransition F f f' a b square s L e w j l hj hl)
      v j' l' hj' hl' =
      relativeOverlapTransition F f f' a b square s L e w' j' l'
        (by rw [← hj', Category.assoc, hj, hw]) (by rw [← hl', Category.assoc, hl, hw]) := by
  rw [relativeOverlapTransition_eq F f f' a b square s L e w' j' l'
      (by rw [← hj', Category.assoc, hj, hw]) (by rw [← hl', Category.assoc, hl, hw])
      (w' ≫ b) (j' ≫ a) (l' ≫ a) rfl rfl rfl,
    relativeOverlapTransition_eq F f f' a b square s L e w j l hj hl
      (w ≫ b) (j ≫ a) (l ≫ a) rfl rfl rfl]
  rw [← pullHom_pullHom' (F := F) (f := fun _ : Unit => f) (sq := fun _ _ => s)
    (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e)
    v (w ≫ b) (w' ≫ b) (i₁ := ()) (i₂ := ()) (j ≫ a) (l ≫ a) (j' ≫ a) (l' ≫ a)
    (by rw [← Category.assoc, hw])
    (by rw [Category.assoc, square, ← Category.assoc, hj])
    (by rw [Category.assoc, square, ← Category.assoc, hl])
    (by rw [← Category.assoc, hj']) (by rw [← Category.assoc, hl'])]
  simp only [pullHom, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app_assoc
      a.op.toLoc j.op.toLoc v.op.toLoc (j ≫ a).op.toLoc j'.op.toLoc (j' ≫ a).op.toLoc
      rfl (by rw [← hj']; rfl) rfl,
    F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app
      a.op.toLoc l.op.toLoc v.op.toLoc (l ≫ a).op.toLoc l'.op.toLoc (l' ≫ a).op.toLoc
      rfl (by rw [← hl']; rfl) (by rw [← hl', Category.assoc]; rfl)]

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to identify the two comparisons on the chosen double
overlap. They then agree on all charts of the changed cover. -/
theorem pullHom'_eq_relativeOverlapTransition
    (e' : (F.map s'.p₁.op.toLoc).toFunctor.obj S ⟶ (F.map s'.p₂.op.toLoc).toFunctor.obj S)
    (he : e' = relativeOverlapTransition F f f' a b square s L e s'.p s'.p₁ s'.p₂ s'.hp₁ s'.hp₂)
    {Z : C} (w : Z ⟶ Y') (j l : Z ⟶ X') (hj : j ≫ f' = w) (hl : l ≫ f' = w) :
    pullHom' (F := F) (f := fun _ : Unit => f') (sq := fun _ _ => s')
      (obj := fun _ => S) (obj' := fun _ => S) (fun _ _ => e') w (i₁ := ()) (i₂ := ()) j l hj hl =
      relativeOverlapTransition F f f' a b square s L e w j l hj hl := by
  let v := s'.isPullback.lift j l (hj.trans hl.symm)
  have hv₁ : v ≫ s'.p₁ = j := s'.isPullback.lift_fst _ _ _
  have hv₂ : v ≫ s'.p₂ = l := s'.isPullback.lift_snd _ _ _
  have hw : v ≫ s'.p = w := by rw [← s'.hp₁, ← Category.assoc, hv₁, hj]
  rw [pullHom'_eq_pullHom _ _ _ _ v hj hl hv₁ hv₂, he]
  exact relativeOverlapTransition_naturality F f f' a b square s L e v s'.p w hw
    s'.p₁ s'.p₂ s'.hp₁ s'.hp₂ j l hv₁ hv₂

end
end Fpt.MilneConstant
