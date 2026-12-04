import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantExtension
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FullConstants
import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField

/-! Passing from the given finite field to the full field of constants of the
arithmetic curve preserves its geometric function field in the chosen closure. -/
namespace Fpt.MilneConstant.ShaTate
open FunctionField AlgebraicCurve
noncomputable section

section Tower
variable (k c D S : Type) [Field k] [Field c] [Field D] [Field S]
  [Algebra k c] [Algebra c D] [Algebra k D] [IsScalarTower k c D]
  [Algebra D S] [Algebra c S] [IsScalarTower c D S]
  [Algebra k S] [IsScalarTower k D S] [IsScalarTower k c S] [Algebra.IsSeparable k c]

theorem geometricConstants_carrier_eq :
    (separableClosure k S : Set S) = (separableClosure c S : Set S) :=
  congrArg (fun I : IntermediateField k S => (I : Set S))
    (separableClosure.eq_restrictScalars_of_isSeparable k c S)

include D in
theorem geometricFunctionField_eq :
    geometricConstantExtension k D S = geometricConstantExtension c D S :=
  congrArg (IntermediateField.adjoin D) (geometricConstants_carrier_eq k c S)

/-- This comparison of the two algebraic constant fields is the identity
inside the chosen separable closure. -/
def geometricConstantsEquiv : separableClosure k S ≃+* separableClosure c S :=
  (IntermediateField.equivOfEq (separableClosure.eq_restrictScalars_of_isSeparable k c S)).toRingEquiv

theorem geometricConstantsEquiv_apply (x : separableClosure k S) :
    (geometricConstantsEquiv k c S x : S) = x := rfl

end Tower

variable (k D : Type) [Field k] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
local notation "c₀" => algebraicClosure k D

theorem finite_fullConstants : Finite (c₀) := by
  have : Algebra.EssFiniteType k D := essFiniteType k D
  have : Module.Finite k (c₀) := FieldTheory.finite_algebraic_subextension k (c₀) D
  exact Module.finite_of_finite k

/-- The proper smooth model over the complete arithmetic constant field. -/
def arithmeticFullConstantModel : CurveModel (c₀) D := by
  letI : Finite (c₀) := finite_fullConstants k D
  exact Classical.choice <| CurveModel.nonempty_of_perfectField (c₀) D
    (exists_transcendental_finite_fullConstants k D)

end
end Fpt.MilneConstant.ShaTate
