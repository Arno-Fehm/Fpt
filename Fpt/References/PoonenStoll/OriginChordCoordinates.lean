import Fpt.References.PoonenStoll.OriginChordFunctions
import Fpt.References.PoonenStoll.OriginFunctionField

/-! Affine coordinates of the units representing vertical and nonvertical lines. -/
namespace Fpt.PoonenStoll.PrincipalDivisors
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction Polynomial
variable {K : Type*} [Field K] (W : WeierstrassCurve K)
local notation "F" => W.toAffine.FunctionField
local notation "R" => W.toAffine.CoordinateRing
local notation "i" => algebraMap K F

theorem vertical_val (r : K) :
    (vertical W.toAffine r).val = xCoord W - i r := by
  change algebraMap R F (AdjoinRoot.of _ (X - C r)) = _
  simp only [map_sub]
  rw [IsScalarTower.algebraMap_apply K R F]
  rfl

theorem line_val (r s m : K) :
    (line W.toAffine (linePolynomial r s m)).val =
      yCoord W - (i m * (xCoord W - i r) + i s) := by
  change algebraMap R F (AdjoinRoot.mk _ (X - C (linePolynomial r s m))) = _
  simp only [map_sub, AdjoinRoot.mk_X]
  change yCoord W - algebraMap R F (AdjoinRoot.of _ (C m * (X-C r) + C s)) = _
  simp only [map_add, map_mul, map_sub]
  rw [IsScalarTower.algebraMap_apply K R F m, IsScalarTower.algebraMap_apply K R F r,
    IsScalarTower.algebraMap_apply K R F s]
  rfl

end
end Fpt.PoonenStoll.PrincipalDivisors
