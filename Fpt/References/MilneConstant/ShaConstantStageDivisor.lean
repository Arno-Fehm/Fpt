import Fpt.References.MilneConstant.ShaClosedPointOrder
import Fpt.References.MilneConstant.ShaKummerStageOrder
import Fpt.References.MilneConstant.ShaGeometricProlongation

/-! Transport of the finite-stage divisor along the geometric curve's function-field
identification. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField IntermediateField
attribute [local instance] Classical.decEq

variable {k κ D : Type} [Field k] [CharP k 3] [Finite k] [Field κ] [IsAlgClosed κ]
  [Field D] [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D]
  [FunctionField k D] [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
  (C : Scheme.{0}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
  [curve : IsCurve (C ↘ Spec (.of κ))] [smooth : SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S
local notation "F" => C.functionField

include smooth curve in
/-- Divisibility of the geometric function obtained from a stage embedded in the
constant compositum. The places and ramification indices are those of this stage. -/
theorem stage_function_divisor (e : (Δ) ≃+* F) (B : FiniteGaloisIntermediateField D S)
    (inc : B.toIntermediateField ≤ Δ) (n m : ℕ)
    (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (a : Bˣ) (x : Sˣ) (ξ : S) (root : x^m = Units.map (algebraMap B S).toMonoidHom a)
    (char : ∀ h : (Δ).fixingSubgroup, h.1 (x:S) = ξ ^ (φ (torsionValue n z tz h.1)).val * (x:S)) :
    Additive.ofMul (Units.map (e.toRingHom.comp (IntermediateField.inclusion inc).toRingHom).toMonoidHom a)
      ∈ ShaExt.DivisorClasses.divisibleDivisor C.div m := by
  let : Algebra D F := (e.toRingHom.comp (algebraMap D (Δ))).toAlgebra
  let : Algebra B F := (e.toRingHom.comp (IntermediateField.inclusion inc).toRingHom).toAlgebra
  let : Algebra k F := ((algebraMap D F).comp (algebraMap k D)).toAlgebra
  have : IsScalarTower D B F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k B F := IsScalarTower.of_algebraMap_eq fun t =>
    congrArg (fun b : B => algebraMap B F b) (IsScalarTower.algebraMap_apply k D B t).symm
  let θ : (Δ) →ₐ[D] F := ⟨e.toRingHom, fun _ => rfl⟩
  have : Algebra.IsIntegral B F := ⟨fun y => by
    obtain ⟨b, rfl⟩ := e.surjective y
    exact ((Algebra.IsIntegral.isIntegral (R:=D) b).map θ).tower_top⟩
  exact ShaExt.divisibleDivisor_of_arithmetic_orders (κ:=κ) (k:=k) C m a
    (finite_stage_Kummer_ord B n m z tz localSol φ a x ξ root char)

end
end Fpt.MilneConstant.ShaTate
