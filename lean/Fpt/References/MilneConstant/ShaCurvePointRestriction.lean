import Fpt.References.MilneConstant.ShaCurvePointGroup
import Fpt.References.MilneConstant.ShaConstantModelComparisonExtension

/-! Over its named function field, evaluation at the generic point identifies
the group of maps from a smooth proper curve to the constant elliptic curve
with the group of Weierstrass points. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicCurve WeierstrassCurve
open CategoryTheory.MonObj
open scoped WeierstrassCurve.Affine CategoryTheory.MonObj
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] [DecidableEq F] (M : CurveModel k F)
    (W : WeierstrassCurve k) [W.IsElliptic]

def modelRestriction :
    Additive (Over.mk M.toBase ⟶ Over.mk W.projModelOver) →+
      Additive (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k F))) ⟶ Over.mk W.projModelOver) :=
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k F))) ⟶ Over.mk M.toBase :=
    Over.homMk (arithmeticGenericSource M) (arithmeticGenericSource_comp M)
  ((yonedaMonObj (Over.mk W.projModelOver)).map g.op).hom.toAdditive

def curveMapsEquivFieldPoints :
    Additive (Over.mk M.toBase ⟶ Over.mk W.projModelOver) ≃+ (W⁄F).toAffine.Point := by
  refine (AddEquiv.ofBijective (modelRestriction M W) ⟨?_,?_⟩).trans (fieldPointSectionAddEquiv W).symm
  · intro a b eq
    apply congrArg Additive.ofMul
    apply Over.OverMorphism.ext
    change (show M.C ⟶ W.projModel from a.toMul.left) = b.toMul.left
    exact ext_of_isDominant_of_isSeparated W.projModelOver (a.toMul.w.trans b.toMul.w.symm)
      (arithmeticGenericSource M) (congrArg (fun x => (Additive.toMul x).left) eq)
  · intro a
    obtain ⟨q,hq,_⟩ := existsUnique_extend_modelSection M W.projModelOver a.toMul.left a.toMul.w
    refine ⟨Additive.ofMul (Over.homMk q hq.1),?_⟩
    apply congrArg Additive.ofMul
    exact Over.OverMorphism.ext hq.2

theorem curveMapsEquivFieldPoints_section (q : Over.mk M.toBase ⟶ Over.mk W.projModelOver) :
    fieldPointSection W (curveMapsEquivFieldPoints M W (Additive.ofMul q)) =
      arithmeticGenericSource M ≫ q.left :=
  congrArg (fun x => (Additive.toMul x).left)
    ((fieldPointSectionAddEquiv W).apply_symm_apply (modelRestriction M W (Additive.ofMul q)))

end
end Fpt.MilneConstant.ShaTate
