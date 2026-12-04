import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank

/-! Pullback of elliptic functions along a nonconstant curve map. Its
generic value is the point with the pulled-back Weierstrass coordinates. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry WeierstrassCurve
noncomputable section

universe u
variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    (W : WeierstrassCurve k) (q : C ⟶ W.projModel) [q.IsOver (Spec (.of k))] [IsDominant q]

def curveMapPullback : W.toAffine.FunctionField →ₐ[k] C.functionField where
  __ := q.functionFieldMap.hom.comp W.projModelFunctionFieldEquiv.symm.toRingHom
  commutes' t := by
    change q.functionFieldMap (W.projModelFunctionFieldEquiv.symm
      (algebraMap k W.toAffine.FunctionField t)) = _
    have h := W.projModelFunctionFieldEquiv_baseRingToFunctionField t
    rw [← h, W.projModelFunctionFieldEquiv.symm_apply_apply]
    exact q.functionFieldMap_algebraMap k t

theorem curveMapPullback_generic :
    Spec.map (CommRingCat.ofHom (curveMapPullback W q).toRingHom) ≫
        Spec.map (CommRingCat.ofHom W.projModelFunctionFieldEquiv.toRingHom) ≫
        W.projModel.fromSpecStalk (genericPoint W.projModel) =
      C.fromSpecStalk (genericPoint C) ≫ q := by
  rw [← Spec.map_comp_assoc]
  have eq : CommRingCat.ofHom W.projModelFunctionFieldEquiv.toRingHom ≫
      CommRingCat.ofHom (curveMapPullback W q).toRingHom = q.functionFieldMap := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact congrArg q.functionFieldMap.hom (W.projModelFunctionFieldEquiv.symm_apply_apply t)
  rw [eq, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]

theorem curveMapPullback_isIntegral [W.IsElliptic] [LocallyOfFiniteType (C ↘ Spec (.of k))]
    (hdim : topologicalKrullDim C = 1) :
    letI := (curveMapPullback W q).toAlgebra
    Algebra.IsIntegral W.toAffine.FunctionField C.functionField := by
  let j := curveMapPullback W q
  letI := j.toAlgebra
  haveI : IsScalarTower k W.toAffine.FunctionField C.functionField :=
    IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  have hC := (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff k (X:=C)).mpr hdim
  exact (W.toAffine.isFunctionField.isAlgebraic_of_isFunctionField hC).isIntegral

end
end Fpt.MilneConstant.ShaTate
