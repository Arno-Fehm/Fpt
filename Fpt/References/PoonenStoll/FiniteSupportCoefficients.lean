import Fpt.References.MilneTate.FunctionFieldPlaces
import Nyll.AlgebraicCurves.Places.Rational.RatFuncFiniteSetOfOrdNeZero
import TauCeti.RingTheory.Valuation.RootMonic

/-! Simultaneous good reduction of algebraic coefficients.  The finite set
of bad places is chosen over the rational function field itself, so the
conclusion applies to every prolongation of each remaining place. -/
namespace Fpt.PoonenStoll
open Fpt.MilneTate Polynomial
noncomputable section
universe u
variable {k : Type} {L : Type*} [Field k] [Field L] [Algebra (RatFunc k) L]

private theorem base_integral_away (c : RatFunc k) :
    ∃ S : Finset (Place k), ∀ p ∉ S, p.val c ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨∅,fun _ _ => by simp [hc]⟩
  classical
  have h := (AlgebraicCurve.RationalFunctionField.finite_setOf_ord_ne_zero hc).preimage
    (curvePlace_bijective k).injective.injOn
  refine ⟨h.toFinset, fun p hp => (curvePlace_valuation k p).le_one_iff_le_one.mpr ?_⟩
  have ho : (curvePlace k p).ord c = 0 := not_ne_iff.mp (fun he => hp (h.mem_toFinset.mpr he))
  rw [(curvePlace k p).adicValuation_eq_exp_neg_ord hc, ho,neg_zero,WithZero.exp_zero]

/-- The coefficients of a polynomial over the rational function field are
integral at every place outside one finite set. -/
theorem polynomial_integral_away (q : (RatFunc k)[X]) :
    ∃ S : Finset (Place k), ∀ p ∉ S, ∀ n : ℕ, p.val (q.coeff n) ≤ 1 := by
  classical
  choose S hS using fun n => base_integral_away (q.coeff n)
  refine ⟨q.support.biUnion S, ?_⟩
  intro p hp n
  by_cases hn : n ∈ q.support
  · exact hS n p fun he => hp (Finset.mem_biUnion.mpr ⟨n,hn,he⟩)
  · rw [notMem_support_iff.mp hn,map_zero]
    exact zero_le_one

/-- Every algebraic element is integral away from finitely many places,
simultaneously for all valuations lying above those places. -/
theorem algebraic_integral_away {x : L} (hx : IsIntegral (RatFunc k) x) :
    ∃ S : Finset (Place k), ∀ p ∉ S, ∀ {Γ : Type u} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ),
      (∀ c, p.val c ≤ 1 → w (algebraMap (RatFunc k) L c) ≤ 1) → w x ≤ 1 := by
  classical
  obtain ⟨q,hq,hx⟩ := hx
  obtain ⟨S,hS⟩ := polynomial_integral_away q
  refine ⟨S, ?_⟩
  intro p hp Γ _ w hw
  apply w.le_one_of_root_monic (hq.map (algebraMap (RatFunc k) L))
  · intro i _
    rw [coeff_map]
    exact hw _ (hS p hp i)
  · exact (eval_map _ _).trans hx

/-- A finite collection of nonzero algebraic coefficients has valuation one
at every place above all but a fixed finite set of rational places. -/
theorem algebraic_units_away [Algebra.IsAlgebraic (RatFunc k) L] (s : Finset Lˣ) :
    ∃ S : Finset (Place k), ∀ p ∉ S, ∀ {Γ : Type u} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ),
      (∀ c, p.val c ≤ 1 → w (algebraMap (RatFunc k) L c) ≤ 1) →
      ∀ a ∈ s, w (a : L) = 1 := by
  classical
  choose aSet ha using fun a : Lˣ => algebraic_integral_away.{u}
    (Algebra.IsIntegral.isIntegral (R := RatFunc k) (a : L))
  refine ⟨s.biUnion (fun a => aSet a ∪ aSet a⁻¹), ?_⟩
  intro p hp Γ _ w hw a h
  have ho : p ∉ aSet a ∪ aSet a⁻¹ := fun ht => hp (Finset.mem_biUnion.mpr ⟨a,h,ht⟩)
  have le := ha a p (fun ht => ho (Finset.mem_union_left _ ht)) w hw
  have invle := ha a⁻¹ p (fun ht => ho (Finset.mem_union_right _ ht)) w hw
  apply le_antisymm le
  apply (inv_le_one₀ (zero_lt_iff.mpr ((_root_.map_ne_zero w).mpr a.ne_zero))).mp
  simpa using invle

end
end Fpt.PoonenStoll
