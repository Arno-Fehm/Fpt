import Fpt.References.PoonenStoll.OriginVerticalReduction
import Fpt.References.PoonenStoll.ChordIdeals

/-! The canonical function classes attached to the divisors of vertical
lines, ordinary chords and tangents. -/
namespace Fpt.PoonenStoll.PrincipalDivisors
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Divisor
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
  {G : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace W.Point] [IsTopologicalAddGroup W.Point] [DistribMulAction G W.Point]
  (z : cocycles G W.Point)

theorem functionOf_verticalDivisor {p q : K} (h : W.Nonsingular p q) :
    functionOfPrincipalDivisor W z (verticalDivisor z (.some p q h)) =
      Additive.ofMul (QuotientGroup.mk (vertical W p)) := by
  have eq := functionOfPrincipalDivisor_chord W z (.some p q h) (-Point.some p q h)
  rw [chordFunction_opposite] at eq
  exact congrArg Additive.ofMul eq

theorem functionOf_line {r s p q : K} (ht : W.Nonsingular r s) (hP : W.Nonsingular p q)
    (hn : ¬ (r = p ∧ s = W.negY p q)) :
    functionOfPrincipalDivisor W z
      (chord z (.some r s ht) (.some p q hP) + verticalDivisor z (Point.some r s ht + Point.some p q hP)) =
      Additive.ofMul (QuotientGroup.mk (line W (linePolynomial r s (W.slope r p s q)))) := by
  rw [map_add, Point.add_some hn, functionOf_verticalDivisor]
  have hc := functionOfPrincipalDivisor_chord W z (.some r s ht) (.some p q hP)
  rw [chordFunction, if_neg hn] at hc
  rw [show functionOfPrincipalDivisor W z (chord z (Point.some r s ht) (Point.some p q hP)) =
    _ from congrArg Additive.ofMul hc]
  apply congrArg Additive.ofMul
  change QuotientGroup.mk (_ / _) * QuotientGroup.mk _ = QuotientGroup.mk _
  exact (map_mul (QuotientGroup.mk' _) _ _).symm.trans (congrArg (QuotientGroup.mk' _) (div_mul_cancel _ _))

end
end Fpt.PoonenStoll.PrincipalDivisors
