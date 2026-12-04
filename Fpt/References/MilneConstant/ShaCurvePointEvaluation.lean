import Fpt.References.MilneConstant.ShaCurveGenericMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy

/-! Generic values in the group of Weierstrass points agree with
restriction of the actual morphism to the generic point of the source. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry WeierstrassCurve
open scoped WeierstrassCurve.Affine
noncomputable section
universe u
variable {k F : Type u} [Field k] [Field F] [DecidableEq F] (W : WeierstrassCurve k)
    [W.IsElliptic] [Algebra k F]

def fieldPointSection (p : (W⁄F).toAffine.Point) : Spec (.of F) ⟶ W.projModel :=
  ((W.map (algebraMap k F)).projModelPointsEquiv.symm p).val ≫ W.projModelBaseChange (algebraMap k F)

theorem fieldPointSection_over (p : (W⁄F).toAffine.Point) :
    fieldPointSection W p ≫ W.projModelOver = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
  have h := ((W.map (algebraMap k F)).projModelPointsEquiv.symm p).property
  rw [fieldPointSection, Category.assoc, projModelBaseChange_projModelOver, ← Category.assoc, h, Category.id_comp]

def fieldPointSectionEquiv : (W⁄F).toAffine.Point ≃
    {a : Spec (.of F) ⟶ W.projModel // a ≫ W.projModelOver = Spec.map (CommRingCat.ofHom (algebraMap k F))} := by
  let pb := W.isPullback_projModelBaseChange (algebraMap k F)
  let E := W.map (algebraMap k F)
  let lift (a : {a : Spec (.of F) ⟶ W.projModel // a ≫ W.projModelOver = Spec.map (CommRingCat.ofHom (algebraMap k F))}) :=
    pb.lift a.val (𝟙 _) (by simpa using a.property)
  refine ⟨fun p => ⟨fieldPointSection W p, fieldPointSection_over W p⟩,
    fun a => E.projModelPointsEquiv ⟨lift a,pb.lift_snd ..⟩,fun p => ?_,fun a => ?_⟩
  · apply E.projModelPointsEquiv.symm.injective
    rw [E.projModelPointsEquiv.symm_apply_apply]
    apply Subtype.ext
    apply pb.hom_ext
    · exact pb.lift_fst ..
    · exact (pb.lift_snd ..).trans (E.projModelPointsEquiv.symm p).property.symm
  · apply Subtype.ext
    change (E.projModelPointsEquiv.symm (E.projModelPointsEquiv _)).val ≫ _ = _
    rw [E.projModelPointsEquiv.symm_apply_apply]
    exact pb.lift_fst ..

theorem fieldPointSection_zsmul (p : (W⁄F).toAffine.Point) (m : ℤ) :
    fieldPointSection W (m • p) = fieldPointSection W p ≫ W.projModelMulBy m := by
  rw [fieldPointSection, fieldPointSection, Category.assoc]
  exact (W.projModelPointsEquiv_symm_projModelBaseChange_projModelMulBy (algebraMap k F) p m).symm

theorem fieldPointSection_generic (j : W.toAffine.FunctionField →ₐ[k] F) :
    fieldPointSection W (Affine.Point.map j (Affine.genericPoint W.toAffine)) =
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫
        Spec.map (CommRingCat.ofHom W.projModelFunctionFieldEquiv.toRingHom) ≫
        W.projModel.fromSpecStalk (genericPoint W.projModel) := by
  erw [W.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk, W.SpecMap_projModelPoint,
    Affine.genericPoint_eq_some, fieldPointSection]
  change ((W.map (algebraMap k F)).projModelPointsEquiv.symm (.some _ _ _)).val ≫ _ = _
  erw [projModelPointsEquiv_symm_some_projModelBaseChange]
  refine W.projModelPoint_eq_projModelPoint_iff.mpr ⟨RingHom.ext fun t => (j.commutes t).symm,1,?_⟩
  ext i
  fin_cases i <;> simp

theorem fieldPointSection_curveMap {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    [DecidableEq C.functionField] (q : C ⟶ W.projModel) [q.IsOver (Spec (.of k))] [IsDominant q] :
    fieldPointSection W (Affine.Point.map (curveMapPullback W q) (Affine.genericPoint W.toAffine)) =
      C.fromSpecStalk (genericPoint C) ≫ q :=
  (fieldPointSection_generic W _).trans (curveMapPullback_generic W q)

end
end Fpt.MilneConstant.ShaTate
