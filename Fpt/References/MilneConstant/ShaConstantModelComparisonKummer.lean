import Fpt.References.MilneConstant.ShaConstantModelComparisonPair
import Fpt.References.MilneConstant.ShaConstantModelComparisonFunctionIso
import Fpt.References.MilneConstant.ShaConstantModelComparisonFrobenius
import Fpt.References.MilneConstant.ShaPicardLevel

/-! Compatible Kummer functions on the actual descended model, for use
with pullback of their divided principal divisors and Picard classes. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicCurve
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField IntermediateField
attribute [local instance] Classical.decEq
set_option quotPrecheck false
variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "c₀" => algebraicClosure k D
local notation "Δ" => geometricConstantExtension k D S
local instance kummerPairFullConstants : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance kummerPairFunctionConstants : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance kummerPairConstantsClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local notation "M" => geometricCurveModel k D
local notation "C" => (geometricCurveModel k D).C
local notation "F" => (geometricCurveModel k D).C.functionField
local notation "A" => GeometricPoints (constantModel D)
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelNoetherian

/-- Simultaneous representatives for the two scalar coordinates. They are
related by the very pullback that acts on the geometric Picard group. -/
theorem modelKummer_pullback_pair (s : Galois D) (n m : ℕ) [NeZero m]
    (ζ : (κ)ˣ) (prim : IsPrimitiveRoot ζ m) (z : cocycles (Galois D) A) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion A n →+ ZMod m) :
    let σ := geometricConstantRestriction k D s
    let γ := geometricModelAction k D σ
    ∃ (f : KummerFunction (C).div (geometricConstantMap k D ζ.val) (modelScalar k D n m z tz φ))
      (g : KummerFunction (C).div (geometricConstantMap k D (σ ζ.val))
        (modelScalar k D n m z tz (conjugateCoordinate n m s φ))),
      g.function.val = Additive.ofMul (Units.map γ.hom.functionFieldIso.hom.hom.toMonoidHom f.function.val.toMul) := by
  let d := arithmeticModelDescent k D
  let σ := geometricConstantRestriction k D s
  let γ := geometricModelAction k D σ
  let τ := d.fieldAction σ
  let j := algebraMap (κ) (Δ)
  let ξ := Units.map j.toMonoidHom ζ
  have hξ : IsPrimitiveRoot ξ m := prim.map_of_injective (f:=Units.map j.toMonoidHom) (Units.map_injective j.injective)
  have he (y : Δ) : (M).ffEquiv (τ y) = γ.hom.functionFieldIso.hom.hom ((M).ffEquiv y) :=
    model_functionFieldIso (M) γ y
  have h1 : algebraMap F (SeparableClosure F) ((M).ffEquiv ξ.val) = geometricConstantMap k D ζ.val :=
    congrArg (algebraMap F (SeparableClosure F)) ((M).ffEquiv_algebraMap ζ.val)
  have h2 : algebraMap F (SeparableClosure F) ((M).ffEquiv (τ ξ.val)) = geometricConstantMap k D (σ ζ.val) := by
    apply congrArg (algebraMap F (SeparableClosure F))
    exact (congrArg (M).ffEquiv (d.action_constants σ ζ.val)).trans ((M).ffEquiv_algebraMap (σ ζ.val))
  dsimp only
  rw [← h1,← h2]
  exact geometricKummer_pullback_pair (k:=k) («κ»:=(κ)) (C) (M).ffEquiv s τ γ
    (geometricModelAction_functionField k D s) he n m ξ hξ z tz localSol φ

end
end Fpt.MilneConstant.ShaTate
