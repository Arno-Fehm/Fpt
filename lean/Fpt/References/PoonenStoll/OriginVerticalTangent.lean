import Fpt.References.PoonenStoll.ChordTranslation
import Fpt.References.PoonenStoll.OriginChordCoordinates

/-! The vertical line through the translating point itself, when the
point is not two-torsion. Its pullback is the tangent line divided by
the square of the vertical line, up to a nonzero constant. -/
namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "F" => Affine.FunctionField (shortModel a b)
local notation "i" => algebraMap K F

theorem translate_vertical_tangent {r s : K} (h : (W).toAffine.Nonsingular r s) (hs : s ≠ 0) :
    translateFunction W (.some r s h) (xCoord W - i r) =
      i (-(2*s)) * (PrincipalDivisors.line (W).toAffine
        (linePolynomial r s ((W).toAffine.slope r r s s))).val / (xCoord W - i r)^2 := by
  have h3K : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h3 : (3 : F) = 0 := (map_ofNat i 3).symm.trans ((congrArg i h3K).trans (map_zero i))
  have h2 : (2 : K) ≠ 0 := fun h => by have := (CharP.cast_eq_zero_iff K 3 2).mp h; omega
  have hn : s ≠ (W).toAffine.negY r s := by
    intro he
    have he' : s = -s := by simpa [shortModel, Affine.negY] using he
    exact (mul_ne_zero h2 hs) (by linear_combination he')
  have hsl : (W).toAffine.slope r r s s = -a/(2*s) := by
    rw [Affine.slope_of_Y_ne rfl hn]
    simp [shortModel, Affine.negY, h3K, two_mul]
  have hr : (i s)^2 = (i r)^3 - i a * i r + i b := by
    have e : s^2 = r^3 - a*r + b := by
      simpa [shortModel, sub_eq_add_neg] using ((W).toAffine.equation_iff r s).mp h.1
    simpa only [map_pow, map_add, map_sub, map_mul] using congrArg i e
  have hg : (yCoord W)^2 = (xCoord W)^3 - i a * xCoord W + i b := by
    have e := (((W).toAffine⁄F).equation_iff _ _).mp (genericEquation W)
    change (yCoord W)^2 + i 0*xCoord W*yCoord W + i 0*yCoord W = (xCoord W)^3 +
      i 0*(xCoord W)^2 + i (-a)*xCoord W + i b at e
    simpa only [map_zero, zero_mul, add_zero, map_neg, neg_mul, sub_eq_add_neg] using e
  have hs' : i s ≠ 0 := (map_ne_zero i).mpr hs
  have h2' : (2 : F) ≠ 0 := by rw [← map_ofNat i 2]; exact (map_ne_zero i).mpr h2
  rw [map_sub, AlgHom.commutes, (translateFunction_coordinates W h).1,
    PrincipalDivisors.line_val, hsl]
  change _ ^ 2 + i 0 * _ - i 0 - _ - _ - _ = _
  simp only [map_zero, zero_mul, add_zero, sub_zero, map_neg, map_mul, map_ofNat, map_div₀]
  field_simp [h2', hs', sub_ne_zero.mpr (xCoord_ne_constant W r)]
  linear_combination hg - hr + (i r)^2*(xCoord W - i r)*h3

end
end Fpt.PoonenStoll.EllipticFunction
