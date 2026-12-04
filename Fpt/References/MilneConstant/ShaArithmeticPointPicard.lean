import Fpt.References.MilneConstant.ShaArithmeticGenericPoint
import Fpt.References.MilneConstant.ShaIntegralPicardDetection
import Fpt.References.MilneConstant.ShaGenericPicardDivisor

/-! Weil functions on the elliptic equation represent the finite Picard
coordinates of the actual arithmetic point character. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois FunctionField WeierstrassCurve TauCeti
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {k D κ F : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [IsAlgClosed κ]
    [Field F] [Algebra κ F] [Algebra κ (SeparableClosure F)] [IsScalarTower κ F (SeparableClosure F)]
local instance : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero
local notation "W" => constantModel κ
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)
local notation "A" => GeometricPoints (constantModel D)

def arithmeticWeilTest (e : (Δ) ≃+* F) (n : ℕ) {ζ : κˣ} (prim : IsPrimitiveRoot ζ (2^n))
    (hn : ((2^n:ℕ):κ) ≠ 0) (T : Submodule.torsionBy ℤ (W).toAffine.Point ((2^n:ℕ):ℤ)) :
    JacobianTate.torsion A n →+ ZMod (2^n) :=
  (weilCoordinate W hn prim T).comp
    ((torsionIndexCongr (by norm_cast : (2:ℤ)^n = ((2^n:ℕ):ℤ))).toAddMonoidHom.comp
      (arithmeticTorsionOverConstants (κ:=κ) e n).toAddMonoidHom)

theorem arithmeticGenericPoint_weilTest (e : (Δ) ≃+* F) (j : (W).toAffine.FunctionField →ₐ[κ] F)
    (n : ℕ) {ζ : κˣ} (prim : IsPrimitiveRoot ζ (2^n)) (hn : ((2^n:ℕ):κ) ≠ 0)
    {p : ((W)⁄(SeparableClosure F)).toAffine.Point}
    {χ : Galois F → Submodule.torsionBy ℤ (W).toAffine.Point ((2^n:ℕ):ℤ)}
    (div : IsGenericDivision W ((2^n:ℕ):ℤ) j p χ)
    (T : Submodule.torsionBy ℤ (W).toAffine.Point ((2^n:ℕ):ℤ)) :
    levelTest (fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ :
      (Δ).fixingSubgroup)) n (arithmeticWeilTest e n prim hn T) (geometricPointCharacter k (arithmeticGenericPoint e j)) =
      fun σ => weilCoordinate W hn prim T (χ σ) := by
  have hm : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by norm_cast
  let ψ := fun σ => torsionIndexCongr hm (χ σ)
  have div' : IsGenericDivision W ((2:ℤ)^n) j p ψ := by
    refine ⟨?_,div.2⟩
    rw [← hm]
    exact div.1
  funext σ
  apply congrArg (weilCoordinate W hn prim T)
  apply Subtype.ext
  apply (extendConstantPoint_injective (B:=SeparableClosure F) W)
  let h : (Δ).fixingSubgroup := ⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩
  let z := geometricPointCharacter k (arithmeticGenericPoint e j) h
  let x : JacobianTate.torsion A n := ⟨z.val n,AddCommGroup.tateModule.pow_zsmul_coe z n⟩
  exact (arithmeticTorsionOverConstants_spec (κ:=κ) e n x).trans
    (arithmeticGenericPoint_character e j n div' σ)

variable (C : Scheme.{0}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
    [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
    [IsProper (C ↘ Spec (.of κ))]
    [Algebra κ C.functionField] [Algebra κ (SeparableClosure C.functionField)]
    [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]

theorem exists_arithmetic_point_weil_function (e : (Δ) ≃+* C.functionField)
    (j : (W).toAffine.FunctionField →ₐ[κ] C.functionField) (hF : TauCeti.IsFunctionField κ C.functionField)
    (constants : algebraMap κ C.functionField = (C ↘ Spec (.of κ)).functionFieldConstants)
    (n : ℕ) {ζ : κˣ} (prim : IsPrimitiveRoot ζ (2^n)) (hn : ((2^n:ℕ):κ) ≠ 0)
    (T : Submodule.torsionBy ℤ (W).toAffine.Point ((2^n:ℕ):ℤ)) :
    let ξ := algebraMap κ (SeparableClosure C.functionField) (ζ:κ)
    let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ : (Δ).fixingSubgroup)
    let test := levelTest r n (arithmeticWeilTest e n prim hn T) (geometricPointCharacter k (arithmeticGenericPoint e j))
    ∃ (v : (W).toAffine.FunctionFieldˣ) (f : KummerFunction C.div ξ test),
      TauCeti.Divisor.principal (W).toAffine.isFunctionField v =
        ((2^n:ℕ):ℤ) • (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint ((W).toAffine.pointEquivDegreeOnePlace T.val).val -
          TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (Place.infinity (W).toAffine)) ∧
      f.function.val.toMul = Units.map j.toMonoidHom v := by
  intro ξ r test
  have integral : letI := j.toAlgebra; Algebra.IsIntegral (W).toAffine.FunctionField C.functionField := by
    let := j.toAlgebra
    have : IsScalarTower κ (W).toAffine.FunctionField C.functionField := IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
    exact ((W).toAffine.isFunctionField.isAlgebraic_of_isFunctionField hF).isIntegral
  obtain ⟨p,χ,div,reps⟩ := exists_algebraic_Kummer_coordinates C W (2^n) hn prim constants j integral
  have eq : test = _ := arithmeticGenericPoint_weilTest e j n prim hn div T
  rw [eq]
  exact reps T

end
end Fpt.MilneConstant.ShaTate
