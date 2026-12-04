import Fpt.References.PoonenStoll.OriginChordFunctions
import Fpt.References.PoonenStoll.OriginChordCoordinates

/-! Coordinate values and divisors of the vertical and ordinary lines
appearing in translation of a chord function. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction Polynomial
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
local notation "F" => W.FunctionField
local notation "R" => W.CoordinateRing
local notation "i" => algebraMap K F

theorem chordFunction_opposite {p q : K} (h : W.Nonsingular p q) :
    chordFunction W (.some p q h) (-Point.some p q h) = vertical W p := by
  rw [Point.neg_some, chordFunction, if_pos]
  exact ⟨rfl, (W.negY_negY p q).symm⟩

theorem vertical_ideal {p q : K} (h : W.Nonsingular p q) :
    toPrincipalIdeal R F (vertical W p) =
      pointIdeal W (.some p q h) * pointIdeal W (-Point.some p q h) := by
  rw [← chordFunction_opposite W h, ← chordFunction_ideal, add_neg_cancel]
  exact div_one _

/-- The ideal of a nonvertical chord or tangent is the product of the
three point ideals of its intersections with the curve, with multiplicity. -/
theorem line_ideal {r s p q : K} (ht : W.Nonsingular r s) (hP : W.Nonsingular p q)
    (hne : ¬ (r = p ∧ s = W.negY p q)) :
    toPrincipalIdeal R F (line W (linePolynomial r s (W.slope r p s q))) =
      pointIdeal W (.some r s ht) * pointIdeal W (.some p q hP) *
        pointIdeal W (-(Point.some r s ht + Point.some p q hP)) := by
  have hc := chordFunction_ideal W (.some r s ht) (.some p q hP)
  rw [chordFunction, if_neg hne, _root_.map_div] at hc
  have hv := vertical_ideal W (nonsingular_add ht hP hne)
  rw [Point.add_some hne] at hc ⊢
  rw [hv] at hc
  have he := (div_eq_div_iff_mul_eq_mul).mp hc
  apply mul_right_cancel
  exact he.symm.trans (by ac_rfl)

end
end Fpt.PoonenStoll.PrincipalDivisors
