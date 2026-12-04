import Fpt.References.MilneConstant.ShaWeilArithmeticCharacters
import Fpt.References.MilneConstant.ShaWeilCurveMapPicard
import Fpt.References.MilneConstant.ShaWeilConstantMapCharacter
import Fpt.References.MilneConstant.ShaProjectiveWeierstrassModel

/-! Every scheme map to the projective elliptic curve realizes its
generic point's geometric Kummer character by pullback of the
elliptic test-point line bundles. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeierstrassCurve
open Fpt.CharThree Fpt.EllipticGalois Fpt.MilneConstant.ShaExt FunctionField
open scoped WeierstrassCurve.Affine
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.decEq modelArithmeticElliptic modelClassOver modelClassCurve
  modelClassSmooth modelClassProper modelClassNoetherian
variable {k D κ : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [IsAlgClosed κ]
    {C : Scheme.{0}} [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
    [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
    [IsProper (C ↘ Spec (.of κ))]
    (q : C ⟶ (constantModel κ).projModel) [q.IsOver (Spec (.of κ))]
    [Algebra κ (SeparableClosure C.functionField)] [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]

set_option maxHeartbeats 1300000 in
theorem projectiveMap_character_picard
    (e : geometricConstantExtension k D (SeparableClosure D) ≃+* C.functionField)
    (hC : TauCeti.IsFunctionField κ C.functionField)
    (P : ((constantModel κ)⁄C.functionField).toAffine.Point)
    (hP : fieldPointSection (constantModel κ) P = C.fromSpecStalk (genericPoint C) ≫ q)
    (n : ℕ) {ζ : κˣ} (prim : IsPrimitiveRoot ζ (2^n)) (hn : ((2^n:ℕ):κ) ≠ 0)
    (T : Submodule.torsionBy ℤ (constantModel κ).toAffine.Point ((2^n:ℕ):ℤ)) :
    let M := projectiveWeierstrassModel (constantModel κ)
    let hξ := (IsPrimitiveRoot.coe_units_iff.mpr prim).map_of_injective (algebraMap κ C.functionField).injective
    let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ :
      (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup)
    ∃ χ : unramifiedCharacters (S:=SeparableClosure C.functionField) C.div hξ,
      χ.val = levelTest r n (arithmeticWeilTest e n prim hn T) (fieldPointCharacter e P) ∧
      (unramifiedCharacterPicard C hn hξ χ).val = (Pic.mapHom q).toAdditive
        ((ellipticPointPicard (constantModel κ) M T.val).val) := by
  intro M hξ r
  rcases curveMap_dominant_or_constant (k:=κ) q with dom | ⟨p,hp,hq⟩
  · have finite : IsFinite q := finite_curveMap_of_dominant (k:=κ) q
    have flat : Flat q := flat_curveMap_of_dominant (k:=κ) q
    have : IsFinite (show C ⟶ M.C from q) := finite
    have : Flat (show C ⟶ M.C from q) := flat
    have : (show C ⟶ M.C from q).IsOver (Spec (.of κ)) := ‹q.IsOver (Spec (.of κ))›
    let j := curveMapPullback (constantModel κ) q
    have hPoint : P = Affine.Point.map j (Affine.genericPoint (constantModel κ).toAffine) := by
      apply (fieldPointSectionEquiv (constantModel κ)).injective
      exact Subtype.ext (hP.trans (fieldPointSection_curveMap (constantModel κ) q).symm)
    subst P
    have rep := arithmetic_point_character_picard M q rfl e hC n prim hn T
    obtain ⟨χ,hχ,hpic⟩ := rep
    refine ⟨χ,?_,hpic⟩
    change χ.val = levelTest r n _ (geometricPointCharacter k (arithmeticFieldPointHom e _))
    rw [arithmeticFieldPointHom_generic]
    exact hχ
  · let Q := (constantModel κ).projModelPointsEquiv ⟨p,hp⟩
    have hp' : ((constantModel κ).projModelPointsEquiv.symm Q).val = p :=
      congrArg Subtype.val ((constantModel κ).projModelPointsEquiv.symm_apply_apply _)
    have hPoint : P = constantSchemePointMap (constantModel κ) Q := by
      apply (fieldPointSectionEquiv (constantModel κ)).injective
      apply Subtype.ext
      change fieldPointSection (constantModel κ) P = _
      rw [hP,hq,← Category.assoc, AlgebraicCurve.fromSpecStalk_genericPoint_comp_base]
      exact (fieldPointSection_constantSchemePointMap (constantModel κ) Q |>.trans
        (congrArg (Spec.map (CommRingCat.ofHom (algebraMap κ C.functionField)) ≫ ·) hp')).symm
    refine ⟨0,?_,?_⟩
    · rw [hPoint,fieldPointCharacter_constantSchemePointMap,map_zero]
      rfl
    · rw [map_zero,hq]
      exact (picard_constant_pullback (C ↘ _) p _).symm

end
end Fpt.MilneConstant.ShaTate
