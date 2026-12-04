import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.TautologicalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal

/-! Generic and closed fibres of the tautological affine Weierstrass chart. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeierstrassCurve
open scoped WeierstrassCurve.Affine
noncomputable section
universe u
variable {k : Type u} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]

theorem tautological_generic_section :
    Spec.map (CommRingCat.ofHom (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)) ≫ W.tautologicalPoint =
      Spec.map (CommRingCat.ofHom W.projModelFunctionFieldEquiv.toRingHom) ≫ W.projModel.fromSpecStalk (genericPoint W.projModel) := by
  refine Eq.trans ?_ W.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk.symm
  rw [W.tautologicalPoint_def, W.SpecMap_projModelPoint]
  refine W.projModelPoint_eq_projModelPoint_iff.mpr ⟨RingHom.ext fun t => (IsScalarTower.algebraMap_apply k _ _ t).symm,1,?_⟩
  ext i
  fin_cases i <;> simp [Affine.genericX_def,Affine.genericY_def,Affine.CoordinateRing.mk]

private theorem baseEquation {x y : k} (h : W.toAffine.Equation x y) : (W⁄k).toAffine.Equation x y := by
  simpa only [WeierstrassCurve.baseChange,Algebra.algebraMap_self,WeierstrassCurve.map_id] using h

def chartEvaluate {x y : k} (h : W.toAffine.Equation x y) : W.toAffine.CoordinateRing →ₐ[k] k :=
  Affine.CoordinateRing.evalAlgHom (baseEquation W h)

theorem tautological_closed_section {x y : k} (h : W.toAffine.Equation x y) :
    Spec.map (CommRingCat.ofHom (chartEvaluate W h).toRingHom) ≫ W.tautologicalPoint = W.projModelAffinePoint h := by
  rw [W.tautologicalPoint_def,W.SpecMap_projModelPoint,W.projModelAffinePoint_def]
  refine W.projModelPoint_eq_projModelPoint_iff.mpr ⟨RingHom.ext (fun t => (chartEvaluate W h).commutes t),1,?_⟩
  ext i
  fin_cases i <;> simp [chartEvaluate]

theorem affinePointSection_eq_equiv {x y : k} (h : W.toAffine.Nonsingular x y) :
    (W.projModelPointsEquiv.symm (.some x y h)).val = W.projModelAffinePoint h.1 := by
  refine congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_eq.mpr ?_ :
    W.projModelPointsEquiv.symm (.some x y h) = ⟨_,W.projModelAffinePoint_projModelOver h.1⟩)
  have hE := (Projective.equation_some (W' := W.toProjective.map (RingHom.id k)) x y).mpr h.1
  exact (Projective.Point.toAffine_some ((Projective.nonsingular_some _ _).mpr h)).symm.trans
    (W.projModelPointsEquiv_projModelPoint hE (i:=2) (by simp)).symm

end
end Fpt.MilneConstant.ShaTate
