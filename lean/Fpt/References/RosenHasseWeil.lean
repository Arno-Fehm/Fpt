import Fpt.References.RosenCurveEstimate
import Fpt.References.RosenAffineCount
import WeilConjectures.AlgebraicGeometry.Curve.Compactification
import WeilConjectures.ZetaFunction.HasseWeil

/-! The smooth-curve estimates used by the Chebotarev proof, obtained
from smooth proper compactification and the published Hasse–Weil bound. -/

namespace Fpt.Rosen

open AlgebraicGeometry CategoryTheory

universe u

private theorem card_rationalPoint_eq_pointCount {K : Type u} [Field K] [Finite K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
    (E : Type u) [Field E] [Finite E] [Algebra K E] :
    Nat.card (RationalPoint p E) = p.pointCount (Module.finrank K E) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Nat.card K ^ Module.finrank K E := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E), Nat.card_eq_fintype_card]
  have : Polynomial.IsSplittingField K E
      (Polynomial.X ^ Nat.card K ^ Module.finrank K E - Polynomial.X) :=
    hcard ▸ FiniteField.isSplittingField_sub E K
  exact p.nat_card_fieldPoints_congr (Polynomial.IsSplittingField.algEquiv E _)

/-- The Weil bound applies to a fixed smooth curve by compactifying it once.
The coefficient of the exponential error and the size of the boundary
contribution are both independent of the extension degree. -/
theorem smoothCurve_affine_lower {K : Type u} [Field K] [Finite K]
    {U : Scheme.{u}} (f : U ⟶ Spec (CommRingCat.of K))
    [IsCurve f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] :
    ∃ betti B : ℕ, ∀ (E : Type u) [Field E] [Finite E] [Algebra K E],
      let n := Module.finrank K E
      Nat.card K^n + 1 ≤ Nat.card (RationalPoint f E) + betti*Nat.card K^(n/2+1) + B := by
  obtain ⟨c, hcurve, hsmooth, hconn, hfinite, _⟩ := exists_smooth_properCompactification f
  let : IsCurve c.g := hcurve
  let : SmoothOfRelativeDimension 1 c.g := hsmooth
  let : GeometricallyConnected c.g := hconn
  let : IsProper c.g := c.isProper
  let : IsOpenImmersion c.i := c.isOpenImmersion
  let : Smooth c.g := SmoothOfRelativeDimension.smooth 1 c.g
  let : GeometricallyIntegral c.g := GeometricallyIntegral.of_smooth_of_geometricallyConnected c.g
  obtain ⟨B, hB⟩ := rationalPoint_lower_of_hasse_weil c.g c.i hfinite (2*c.g.genus) (by
    intro E _ _ _
    let : Module.Finite K E := Module.Finite.of_finite
    have hpos : Module.finrank K E ≠ 0 := Module.finrank_pos.ne'
    rw [card_rationalPoint_eq_pointCount]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      c.g.abs_pointCount_sub_le_two_mul_genus hpos)
  refine ⟨2*c.g.genus, B, fun E _ _ _ => ?_⟩
  simpa only [c.comm] using hB E

/-- The explicit ring-level estimate follows from the published Hasse–Weil
theorem by taking a smooth open of the affine twist. -/
theorem smooth_weil_estimates_from_library : SmoothCurveWeilEstimates := by
  intro K _ _ U f _ _ _ _ _ hdim
  let : IsIntegral U := GeometricallyIntegral.isIntegral_of_subsingleton f
  let : SmoothOfRelativeDimension 1 f :=
    (smoothOfRelativeDimension_iff_topologicalKrullDim_eq f 1).mpr hdim
  let : GeometricallyConnected f := GeometricallyIntegral.geometricallyConnected f
  let : IsCurve f := { krullDim_le_one := hdim.le }
  exact smoothCurve_affine_lower f

theorem affine_weil_estimates_from_library : AffineWeilEstimates :=
  affine_weil_estimates_of_smooth smooth_weil_estimates_from_library

end Fpt.Rosen
