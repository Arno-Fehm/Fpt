import Fpt.References.MilneConstant.ShaGeometricProlongation
import Fpt.References.MilneConstant.ShaConstantModelComparison

/-! The smooth proper model of the actual geometric constant extension of an
arithmetic function field and the unramified elliptic monodromy on it. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicCurve
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S
local notation "κ" => separableClosure k S
local instance : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))

/-- The base change of the arithmetic smooth proper curve over its full field
of constants, with function field identified with the actual geometric compositum. -/
def geometricCurveModel : CurveModel (κ) (Δ) := descendedGeometricModel k D

end
end Fpt.MilneConstant.ShaTate
