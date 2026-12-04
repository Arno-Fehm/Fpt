import Fpt.References.PoonenStoll.OriginChords
import Fpt.References.PoonenStoll.DivisorFunctions

/-! Rational functions for the elementary chord divisors. Away from the
vertical case the function is the chord (or tangent) divided by the vertical
line at the sum. -/
namespace Fpt.PoonenStoll.PrincipalDivisors
noncomputable section
open WeierstrassCurve.Affine Polynomial Fpt.Kummer
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

private def chartUnit (u : W.CoordinateRing) (hu : u ≠ 0) : W.FunctionFieldˣ :=
  Units.mk0 (algebraMap W.CoordinateRing W.FunctionField u) (fun hz =>
    hu (IsFractionRing.injective W.CoordinateRing W.FunctionField (hz.trans (map_zero _).symm)))

private theorem chartUnit_ideal (u : W.CoordinateRing) (hu : u ≠ 0) :
    (toPrincipalIdeal W.CoordinateRing W.FunctionField (chartUnit W u hu)).val =
      (Ideal.span {u} : Ideal W.CoordinateRing) := by
  rw [coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]
  rfl

def vertical (x : K) : W.FunctionFieldˣ :=
  chartUnit W (CoordinateRing.XClass W x) (CoordinateRing.XClass_ne_zero x)

def line (l : K[X]) : W.FunctionFieldˣ :=
  chartUnit W (CoordinateRing.YClass W l) (CoordinateRing.YClass_ne_zero l)

/-- Miller's chord function, including vertical and identity cases. -/
def chordFunction : W.Point → W.Point → W.FunctionFieldˣ
  | .zero, _ => 1
  | .some _ _ _, .zero => 1
  | .some x y _, .some u v _ =>
    if x = u ∧ y = W.negY u v then vertical W x
    else line W (linePolynomial x y (W.slope x u y v)) / vertical W (W.addX x u (W.slope x u y v))

/-- The ideal-level identity for the chord function. -/
theorem chordFunction_ideal (P Q : W.Point) :
    pointIdeal W P * pointIdeal W Q / pointIdeal W (P + Q) =
      toPrincipalIdeal W.CoordinateRing W.FunctionField (chordFunction W P Q) := by
  cases P with
  | zero => simp [pointIdeal, chordFunction, ← Point.zero_def]
  | some x y h =>
    cases Q with
    | zero => simp [pointIdeal, chordFunction, ← Point.zero_def]
    | some u v h' =>
      by_cases hv : x = u ∧ y = W.negY u v
      · rcases hv with ⟨rfl, rfl⟩
        simp only [chordFunction, eq_self, and_self, if_true, Point.add_of_Y_eq rfl rfl,
          pointIdeal, div_one]
        apply Units.ext
        rw [Units.val_mul, CoordinateRing.XYIdeal'_eq, CoordinateRing.XYIdeal'_eq,
          ← FractionalIdeal.coeIdeal_mul, CoordinateRing.XYIdeal_neg_mul h', vertical, chartUnit_ideal]
        rfl
      · rw [chordFunction, if_neg hv, _root_.map_div, div_eq_div_iff_mul_eq_mul, Point.add_some hv, mul_comm]
        apply Units.ext
        simp only [pointIdeal, Units.val_mul, CoordinateRing.XYIdeal'_eq, vertical, line, chartUnit_ideal,
          ← FractionalIdeal.coeIdeal_mul]
        exact congrArg (fun I : Ideal W.CoordinateRing => (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField))
          (CoordinateRing.XYIdeal_mul_XYIdeal h.left h'.left hv)

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace W.Point] [IsTopologicalAddGroup W.Point] [DistribMulAction Γ W.Point]
  (z : cocycles Γ W.Point)

theorem functionOfPrincipalDivisor_chord (P Q : W.Point) :
    (functionOfPrincipalDivisor W z (Divisor.chord z P Q)).toMul = QuotientGroup.mk (chordFunction W P Q) := by
  apply (functionClass_eq_mk W _ _).mpr
  change (divisorIdeal W
    (FreeAbelianGroup.of P + FreeAbelianGroup.of Q - FreeAbelianGroup.of (P + Q) - FreeAbelianGroup.of 0)).toMul = _
  simp only [divisorIdeal, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
  exact (div_one _).trans (chordFunction_ideal W P Q)

end
end Fpt.PoonenStoll.PrincipalDivisors
