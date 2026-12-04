import Fpt.References.MilneConstant.ShaWeilFlatCoordinates
import Fpt.References.MilneConstant.ShaArithmeticPointPicard

/-! The finite Picard coordinates of the arithmetic elliptic point
attached to a nonconstant curve map are its pullbacks of the test-point
line bundles. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.MilneConstant.ShaExt FunctionField
noncomputable section
attribute [local instance] Classical.decEq modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
variable {k D κ : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [IsAlgClosed κ]
local instance modelArithmeticElliptic : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero
set_option autoImplicit false
variable (M : AlgebraicCurve.CurveModel κ (constantModel κ).toAffine.FunctionField)
    {C : Scheme.{0}} [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
    [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
    [IsProper (C ↘ Spec (.of κ))]
    (q : C ⟶ M.C) [IsFinite q] [Flat q] [q.IsOver (Spec (.of κ))]
    [Algebra κ C.functionField] [Algebra κ (SeparableClosure C.functionField)]
    [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]
    (constants : algebraMap κ C.functionField = (C ↘ Spec (.of κ)).functionFieldConstants)


theorem exists_arithmetic_flatModel_point_picard (e : (geometricConstantExtension k D (SeparableClosure D)) ≃+* C.functionField)
    (hC : TauCeti.IsFunctionField κ C.functionField)
    (n : ℕ) {ζ : κˣ} (prim : IsPrimitiveRoot ζ (2^n)) (hn : ((2^n:ℕ):κ) ≠ 0)
    (T : Submodule.torsionBy ℤ (constantModel κ).toAffine.Point ((2^n:ℕ):ℤ)) :
    let ξ := algebraMap κ (SeparableClosure C.functionField) (ζ:κ)
    let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ : (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup)
    let j := flatModelFunctionFieldMap M q constants
    let test := levelTest r n (arithmeticWeilTest e n prim hn T) (geometricPointCharacter k (arithmeticGenericPoint e j))
    ∃ f : KummerFunction C.div ξ test,
      ((geometricUnramifiedPowersEquivPic C (2^n) hn) (QuotientAddGroup.mk' _ f.function)).val =
        (Pic.mapHom q).toAdditive ((ellipticPointPicard (constantModel κ) M T.val).val) := by
  intro ξ r j test
  obtain ⟨P,δ,div,h⟩ := exists_flatModel_divisionCoordinates (constantModel κ) M q constants hC (2^n) hn prim
  have eq : test = _ := arithmeticGenericPoint_weilTest e j n prim hn div T
  rw [eq]
  exact h T

end
end Fpt.MilneConstant.ShaTate
