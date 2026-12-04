import Fpt.References.MilneConstant.ShaCurvePointEvaluation
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.BaseChange

/-! The additive group of Weierstrass points over a field extension agrees
with the group of sections of the projective model over that field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeierstrassCurve
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open scoped WeierstrassCurve.Affine CategoryTheory.MonObj
noncomputable section
universe u
variable {k F : Type u} [Field k] [Field F] [DecidableEq F] (W : WeierstrassCurve k)
    [W.IsElliptic] [Algebra k F]

private def projectiveSectionsBaseChange :
    (𝟙_ (Over (Spec (.of F))) ⟶ Over.mk (W.map (algebraMap k F)).projModelOver) →*
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k F))) ⟶ Over.mk W.projModelOver) where
  toFun x := Over.homMk (x.left ≫ W.projModelBaseChange (algebraMap k F)) (by
    simpa [projModelBaseChange_projModelOver] using x.w =≫ Spec.map (CommRingCat.ofHom (algebraMap k F)))
  map_one' := by
    ext1
    simp [Hom.one_def]
  map_mul' x y := by
    ext1
    simp only [Hom.mul_def, Over.comp_left, Over.lift_left, mul_projModelOver_left, Category.assoc,
      additionMorphism_projModelBaseChange, Over.homMk_left]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp

def fieldPointSectionHom :
    (W⁄F).toAffine.Point →+ Additive
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k F))) ⟶ Over.mk W.projModelOver) :=
  ((projectiveSectionsBaseChange W).comp
    (W.map (algebraMap k F)).projModelPointsMulEquiv.symm.toMonoidHom).toAdditive

theorem fieldPointSectionHom_left (p : (W⁄F).toAffine.Point) :
    ((fieldPointSectionHom W p).toMul).left = fieldPointSection W p := rfl

def fieldPointSectionAddEquiv :
    (W⁄F).toAffine.Point ≃+ Additive
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k F))) ⟶ Over.mk W.projModelOver) := by
  refine AddEquiv.ofBijective (fieldPointSectionHom W) ⟨?_,?_⟩
  · intro p q eq
    apply (fieldPointSectionEquiv W).injective
    exact Subtype.ext (congrArg (fun x => (Additive.toMul x).left) eq)
  · intro a
    let b := (fieldPointSectionEquiv W).symm ⟨a.toMul.left,a.toMul.w⟩
    refine ⟨b,?_⟩
    apply congrArg Additive.ofMul
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val ((fieldPointSectionEquiv W).apply_symm_apply _)

end
end Fpt.MilneConstant.ShaTate
