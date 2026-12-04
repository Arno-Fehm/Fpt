import Fpt.References.MilneConstant.ThetaCoverHomDescent

/-! The canonical Čech transition on a semilinear graph. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

local notation "𝓜" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

variable {X Y : Scheme.{u}} (p : X ⟶ Y)
local notation "D[" L "]" => ((𝓜).toDescentData (fun _ : Unit => p)).obj L

private theorem pullbackComp_identity (M : Y.Modules) :
    (pullbackComp (𝟙 X) p).app M ≪≫ (pullbackCongr (Category.id_comp p)).app M =
      (pullbackId X).app ((Scheme.Modules.pullback p).obj M) := by
  apply Iso.ext
  apply (cancel_epi ((pullbackComp (𝟙 X) p).inv.app M)).mp
  change (pullbackComp (𝟙 X) p).inv.app M ≫ (pullbackComp (𝟙 X) p).hom.app M ≫
      (pullbackCongr (Category.id_comp p)).hom.app M =
    (pullbackComp (𝟙 X) p).inv.app M ≫ (pullbackId X).hom.app _
  rw [Iso.inv_hom_id_app_assoc]
  have h := congrArg (fun t => t.app M) (pseudofunctor_right_unitality p)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
  change (pullbackComp (𝟙 X) p).inv.app M ≫ ((pullbackId X).hom.app
    ((Scheme.Modules.pullback p).obj M) ≫ 𝟙 _) = (pullbackCongr (Category.id_comp p)).hom.app M at h
  rw [Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem descentMapComp_inv_app {Z : Scheme.{u}} (f : Z ⟶ X)
    {q : Z ⟶ Y} (w : f ≫ p = q) (M : Y.Modules) :
    ((𝓜).mapComp' p.op.toLoc f.op.toLoc q.op.toLoc
      (by rw [← w]; rfl)).inv.toNatTrans.app M =
      ((pullbackComp f p).app M ≪≫ (pullbackCongr w).app M).hom := by
  subst q
  change (pullbackComp f p).hom.app M = _
  simp [pullbackCongr]

set_option backward.isDefEq.respectTransparency false in
private theorem descentMapComp_hom_app {Z : Scheme.{u}} (f : Z ⟶ X)
    {q : Z ⟶ Y} (w : f ≫ p = q) (M : Y.Modules) :
    ((𝓜).mapComp' p.op.toLoc f.op.toLoc q.op.toLoc
      (by rw [← w]; rfl)).hom.toNatTrans.app M =
      ((pullbackComp f p).app M ≪≫ (pullbackCongr w).app M).inv := by
  subst q
  change (pullbackComp f p).inv.app M = _
  simp [pullbackCongr]

set_option backward.isDefEq.respectTransparency false in
/-- In the order identity then semilinear map, the canonical overlap
transition is the inverse of the semilinear linearization, after
identifying the identity pullback. -/
theorem lineBundle_cech_transition_semilinear (M : Y.Modules) (f : X ⟶ X) (w : f ≫ p = p) :
    (D[M]).hom p (i₁ := ()) (i₂ := ()) (𝟙 X) f (Category.id_comp p) w =
      ((pullbackId X).app ((Scheme.Modules.pullback p).obj M)).hom ≫
        ((pullbackComp f p).app M ≪≫ (pullbackCongr w).app M).inv := by
  have h₁ := descentMapComp_inv_app p (𝟙 X) (Category.id_comp p) M
  have h₂ := descentMapComp_hom_app p f w M
  have hid := congrArg Iso.hom (pullbackComp_identity p M)
  exact congrArg₂ (· ≫ ·) (h₁.trans hid) h₂

end
end Fpt.MilneConstant
