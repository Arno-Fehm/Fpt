/-
Adapted from anthropics/fermats-last-theorem (Apache-2.0).
https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_reducePoint_some_eq_zero_iff.lean
The imports and namespaces are adapted to the Fpt Lean project.
-/
import Fpt.References.FermatsLastTheorem.IntegralOrdinate
import Fpt.References.FermatsLastTheorem.ReduceIntegral
import Fpt.References.FermatsLastTheorem.Reduction

namespace WeierstrassCurve

set_option autoImplicit false

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

theorem reducePoint_some_eq_zero_iff
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x y : K} (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.reducePoint_alt R W (.some x y h) = .zero ↔
      ¬ IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 := by
  classical
  constructor
  · intro h0 hx
    have hy : valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1 :=
      WeierstrassCurve.valuation_le_one_of_equation R W h.left hx
    obtain ⟨h', hsome⟩ := WeierstrassCurve.reducePoint_some R W h hx hy
    rw [hsome] at h0
    exact Affine.Point.some_ne_zero h' (h0.trans (Affine.Point.zero_def).symm)
  · intro hx
    show (if _ : valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1
        then _ else Affine.Point.zero) = Affine.Point.zero
    rw [dite_eq_right (fun hc => hx hc.1)]

end WeierstrassCurve
