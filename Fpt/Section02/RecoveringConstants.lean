import Fpt.Section02.PoleReduction
import Fpt.Section02.ExpressionSyntax
import Fpt.Section02.PrimeCoefficientConverse

/-! Section 2.7. Coefficient recovery for a finite list of rational
expressions, and the uniform reduction of Theorem 1.1 to a pole predicate. -/
namespace Fpt
open Polynomial

/-- Theorem 1.1 follows if Section 3 supplies one uniform pole predicate
in every positive characteristic. The formula may depend on p. -/
theorem uniformPolynomialRing_of_polePredicates
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ (ℓ : ℕ) (Φ : BinaryFormula), IsPolePredicate p ℓ Φ) :
    UniformPolynomialRingTheorem := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ℓ,Φ,hΦ⟩ := h p
  exact poleReduction p ℓ Φ hΦ

/-- Lemma 2.29 in syntax allowing arbitrarily nested rational operations. -/
theorem coefficientClasses_for_terms {p ℓ Q n : ℕ} [Fact p.Prime]
    {Φ : BinaryFormula} (r : Fin n → RationalTerm p) (hΦ : IsPolePredicate p ℓ Φ)
    (hQp : IsPower p Q) (hQ : 25≤Q) :
    ∃ Ψ : EFormula (CoefficientFormula.Free n), ∀ (k : Type) [Field k] [Finite k] [CharP k p],
      (∀ (u : RatFunc k) (z : Fin n → RatFunc k), ¬IsConstant u →
        (Ψ.Realize (Sum.elim ![u] z) ↔ ∃ P : Polynomial k, ∀ i,
          (r i).Defined u (aeval u P) ∧ asEquivalent p (z i) ((r i).eval u (aeval u P)))) ∧
      (∀ (u : RatFunc k) (z : Fin n → RatFunc k), IsConstant u →
        Ψ.Realize (Sum.elim ![u] z) → ∀ i, ∃ c : k, asEquivalent p (z i) (RatFunc.C c)) := by
  obtain ⟨Ψ,hΨ⟩ := PoleReductionProof.coefficientClasses (fun i => (r i).clear) hΦ hQp hQ
  refine ⟨Ψ,?_⟩
  intro k _ _ _
  refine ⟨?_,(hΨ k).constant⟩
  intro u z hu
  rw [(hΨ k).nonconstant u z hu]
  apply exists_congr
  intro P
  apply forall_congr'
  intro i
  obtain ⟨hd,hv⟩ := (r i).clear_correct u (aeval u P)
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨hd.mp h,by rwa [← hv (hd.mp h)]⟩
  · rintro ⟨h,hz⟩
    exact ⟨hd.mpr h,by rwa [hv h]⟩

end Fpt
