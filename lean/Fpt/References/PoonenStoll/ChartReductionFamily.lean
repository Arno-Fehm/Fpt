import Fpt.References.PoonenStoll.ChartSpecialization

/-! Simultaneous integral models of a global family of chart polynomials
after a local coefficient embedding. Nonvanishing and degrees of the
reduced polynomials are independent of the place outside a finite set. -/
namespace Fpt.PoonenStoll
open Polynomial IsLocalRing
noncomputable section
universe u
variable {k D ι : Type} [Field k] [Field D] [Algebra (RatFunc k) D]
  [Algebra.IsAlgebraic (RatFunc k) D] [Fintype ι]

theorem chart_family_models_away (P : ι → D[X]) :
    ∃ S : Finset (Place k), ∀ p ∉ S, ∀ {L : Type} [Field L] (j : D →+* L)
      {Γ : Type u} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ),
      (∀ c, p.val c ≤ 1 → w (j (algebraMap (RatFunc k) D c)) ≤ 1) →
      ∃ Q : ι → w.valuationSubring[X], ∀ i,
        (Q i).map w.valuationSubring.subtype = (P i).map j ∧
        ((Q i).map (residue w.valuationSubring) ≠ 0 ↔ P i ≠ 0) ∧
        ((Q i).map (residue w.valuationSubring)).natDegree = (P i).natDegree := by
  classical
  obtain ⟨S, hS⟩ := chart_coefficients_units_away.{u} (k := k) Finset.univ P
  refine ⟨S, ?_⟩
  intro p hp L _ j Γ _ w hw
  have supp (i : ι) := support_map_of_injective (P i) j.injective
  have units (i : ι) (n) (hn : n ∈ ((P i).map j).support) : w (((P i).map j).coeff n) = 1 := by
    rw [coeff_map]
    exact hS p hp (w.comap j) hw i (Finset.mem_univ _) n (supp i ▸ hn)
  choose Q hQ hred using fun i => exists_integral_polynomial_of_unit_coeffs w _ (units i)
  refine ⟨Q, fun i => ⟨hQ i, ?_, ?_⟩⟩
  · apply not_congr
    rw [← support_eq_empty, ← support_eq_empty, hred, supp]
  · simp only [natDegree, degree, hred, supp]

end
end Fpt.PoonenStoll
