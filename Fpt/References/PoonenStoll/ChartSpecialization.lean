import Fpt.References.PoonenStoll.FiniteSupportCoefficients
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! A finite list of chart polynomials over an algebraic extension of
k(T) has the same monomial supports after reduction at every prolongation
of all but finitely many places of k(T). -/
namespace Fpt.PoonenStoll
open Polynomial
noncomputable section
universe u
variable {k L ι : Type} [Field k] [Field L] [Algebra (RatFunc k) L]
variable [Algebra.IsAlgebraic (RatFunc k) L]

theorem chart_coefficients_units_away (s : Finset ι) (P : ι → L[X]) :
    ∃ S : Finset (Place k), ∀ p ∉ S, ∀ {Γ : Type u} [LinearOrderedCommGroupWithZero Γ]
      (w : Valuation L Γ), (∀ c, p.val c ≤ 1 → w (algebraMap (RatFunc k) L c) ≤ 1) →
      ∀ i ∈ s, ∀ n ∈ (P i).support, w ((P i).coeff n) = 1 := by
  classical
  let unit (c : L) : Lˣ := if h : c = 0 then 1 else Units.mk0 c h
  let coeffs := s.biUnion fun i => (P i).coeffs.image unit
  obtain ⟨S, hS⟩ := algebraic_units_away.{u} (k := k) coeffs
  refine ⟨S, fun p hp Γ _ w hw i hi n hn => ?_⟩
  have nz := mem_support_iff.mp hn
  have mem : unit ((P i).coeff n) ∈ coeffs :=
    Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ ((P i).coeff_mem_coeffs nz)⟩
  simpa [unit, nz] using hS p hp w hw _ mem

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)

/-- A polynomial whose nonzero coefficients have value one admits an
integral model with exactly the same nonzero terms in its reduction. -/
theorem exists_integral_polynomial_of_unit_coeffs (P : K[X])
    (good : ∀ n ∈ P.support, w (P.coeff n) = 1) :
    ∃ Q : w.valuationSubring[X], Q.map w.valuationSubring.subtype = P ∧
      (Q.map (IsLocalRing.residue w.valuationSubring)).support = P.support := by
  classical
  have h : (P.coeffs : Set K) ⊆ w.valuationSubring.toSubring := by
    rintro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    exact (good n hn).le
  let Q := P.toSubring w.valuationSubring.toSubring h
  refine ⟨Q, map_toSubring .., ?_⟩
  have coeff (n : ℕ) : ((Q.coeff n : w.valuationSubring) : K) = P.coeff n :=
    coeff_toSubring ..
  ext n
  simp only [mem_support_iff, coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit]
  constructor
  · intro hn hzero
    have zero : Q.coeff n = 0 := Subtype.ext ((coeff n).trans hzero)
    exact hn.ne_zero zero
  · intro hn
    apply (Valuation.integer.integers w).isUnit_of_one'
    change w ((Q.coeff n).val) = 1
    rw [coeff, good n (mem_support_iff.mpr hn)]

end
end Fpt.PoonenStoll
