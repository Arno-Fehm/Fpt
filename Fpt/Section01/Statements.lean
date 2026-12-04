import Fpt.Language
import Fpt.Section01.Notation

/-! The uniformity quantifiers of Theorem 1.1 and the pole-predicate
hypothesis (i)–(ii). The syntax is chosen once, before the constant field. -/

namespace Fpt

/-- The soundness clause includes constant parameters. The polynomial-input
clause is required only for nonconstant parameters and prime-field coefficients. -/
structure IsPolePredicate (p ℓ : ℕ) [Fact p.Prime] (Φ : BinaryFormula) : Prop where
  prime : ℓ.Prime
  modulus : if p = 2 then ℓ = 3 else ℓ < p
  sound : ∀ (κ : Type) [Field κ] [Finite κ] [CharP κ p] (b u : RatFunc κ),
    Φ.Holds b u → ∀ (P : Place κ), P.Regular u → ∀ m, P.PoleOfOrder b m → ℓ ∣ m
  complete : ∀ (κ : Type) [Field κ] [Finite κ] [CharP κ p] (b u : RatFunc κ),
    ¬ IsConstant u → InPrimePolyRing p b u → Φ.Holds b u

def DefinesPolyRing (p : ℕ) (φ : BinaryFormula) : Prop :=
  ∀ (κ : Type) [Field κ] [Finite κ] [CharP κ p] (x u : RatFunc κ),
    φ.Holds x u ↔ InPolyRing x u

/-- Theorem 1.1 for a fixed prime p. -/
def PolynomialRingTheorem (p : ℕ) : Prop := ∃ φ : BinaryFormula, DefinesPolyRing p φ

/-- The statement of Theorem 1.1 over all positive characteristics. -/
def UniformPolynomialRingTheorem : Prop := ∀ p : ℕ, p.Prime → PolynomialRingTheorem p

/-- The implication proved in Section 2. Section 3 supplies the pole
predicate in the manuscript. -/
def PoleReduction (p : ℕ) [Fact p.Prime] :=
  ∀ (ℓ : ℕ) (Φ : BinaryFormula), IsPolePredicate p ℓ Φ → PolynomialRingTheorem p

theorem IsPolePredicate.coprime {p ℓ : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula}
    (h : IsPolePredicate p ℓ Φ) : ℓ.Coprime p := by
  apply (Nat.coprime_primes h.prime hp.out).mpr
  by_cases h₂ : p = 2
  · have he := h.modulus
    simp [h₂] at he
    omega
  · have hlt := h.modulus
    simp [h₂] at hlt
    omega

end Fpt
