import Fpt.References.MilneConstant.ShaConstantModelComparisonDescent
import Nyll.AlgebraicCurves.Models.Construction.GeometricallyIntegralOfConstants

/-! The smooth proper model over the full finite constant field and its
actual scalar extension to the geometric constants of the arithmetic field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FunctionField
noncomputable section
set_option quotPrecheck false
variable (k D : Type) [Field k] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
local notation "c₀" => algebraicClosure k D
local notation "M₀" => arithmeticFullConstantModel k D

theorem arithmeticModel_geometricallyIntegral : GeometricallyIntegral (M₀).toBase := by
  letI : Finite (c₀) := finite_fullConstants k D
  exact (M₀).geometricallyIntegral_of_constantsAreBase (constantsAreBase_fullConstants k D)

variable [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "Δ" => geometricConstantExtension k D S
local instance : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)

/-- This witness fixes both the arithmetic curve and its identification with
the original geometric function field in the separable closure of D. -/
def arithmeticModelDescent : ConstantModelDescent (M₀) (geometricConstantsOverFull k D) := by
  letI := arithmeticModel_geometricallyIntegral k D
  exact geometricFullConstantDescent k D

/-- Its coefficient structure and field model coincide with those used for
the Kummer realization of geometric Sha. -/
def descendedGeometricModel : CurveModel (κ) (Δ) := (arithmeticModelDescent k D).model

end
end Fpt.MilneConstant.ShaTate
