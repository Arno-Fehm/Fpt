import Fpt.References.MilneConstant.ShaWeilArithmeticPullback

/-! The unramified-character representation of the arithmetic pullback
coordinates, in the form needed for integral Picard detection. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.MilneConstant.ShaExt FunctionField
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.decEq modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
variable {k D κ : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [IsAlgClosed κ]
attribute [local instance] modelArithmeticElliptic
variable (M : AlgebraicCurve.CurveModel κ (constantModel κ).toAffine.FunctionField)
    {C : Scheme.{0}} [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
    [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
    [IsProper (C ↘ Spec (.of κ))]
    (q : C ⟶ M.C) [IsFinite q] [Flat q] [q.IsOver (Spec (.of κ))]
    [Algebra κ C.functionField] [Algebra κ (SeparableClosure C.functionField)]
    [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]
    (constants : algebraMap κ C.functionField = (C ↘ Spec (.of κ)).functionFieldConstants)

theorem arithmetic_point_character_picard (e : geometricConstantExtension k D (SeparableClosure D) ≃+* C.functionField)
    (hC : TauCeti.IsFunctionField κ C.functionField) (n : ℕ) {ζ : κˣ}
    (prim : IsPrimitiveRoot ζ (2^n)) (hn : ((2^n:ℕ):κ) ≠ 0)
    (T : Submodule.torsionBy ℤ (constantModel κ).toAffine.Point ((2^n:ℕ):ℤ)) :
    let hξ := (IsPrimitiveRoot.coe_units_iff.mpr prim).map_of_injective (algebraMap κ C.functionField).injective
    let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ :
      (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup)
    let j := flatModelFunctionFieldMap M q constants
    ∃ χ : unramifiedCharacters (S:=SeparableClosure C.functionField) C.div hξ,
      χ.val = levelTest r n (arithmeticWeilTest e n prim hn T) (geometricPointCharacter k (arithmeticGenericPoint e j)) ∧
      (unramifiedCharacterPicard C hn hξ χ).val = (Pic.mapHom q).toAdditive ((ellipticPointPicard (constantModel κ) M T.val).val) := by
  intro hξ r j
  have rep := exists_arithmetic_flatModel_point_picard M q constants e hC n prim hn T
  dsimp only at rep
  have tower := IsScalarTower.algebraMap_apply κ C.functionField (SeparableClosure C.functionField) (ζ:κ)
  rw [tower] at rep
  obtain ⟨f,h⟩ := rep
  let χ : unramifiedCharacters (S:=SeparableClosure C.functionField) C.div hξ := ⟨_,⟨f⟩⟩
  refine ⟨χ,rfl,?_⟩
  change ((geometricUnramifiedPowersEquivPic C (2^n) hn) (unramifiedCharacterPowerClass C.div hξ χ)).val = _
  rw [unramifiedCharacterPowerClass_spec C.div hξ χ f]
  exact h

end
end Fpt.MilneConstant.ShaTate
