import Fpt.MathlibLanguage
import Fpt.Section02.PoleReduction

/-! Section 2 in Mathlib's first-order ring language. The pole formula
and the resulting polynomial-ring formula are existential in the sense
of `FirstOrder.Language.BoundedFormula.IsExistential`. -/
namespace Fpt.MathlibLanguage
open FirstOrder
attribute [local instance] Ring.compatibleRingOfRing

/-- The two conditions on a native existential formula with free slots
`(b,u)`. Only the completeness clause restricts the parameter to nonconstants. -/
structure IsPolePredicate (p ℓ : ℕ) [Fact p.Prime] (Φ : Language.ring.Formula (Fin 2)) : Prop where
  existential : Φ.IsExistential
  prime : ℓ.Prime
  modulus : if p=2 then ℓ=3 else ℓ<p
  sound : ∀ (k : Type) [Field k] [Finite k] [CharP k p] (b u : RatFunc k),
    Φ.Realize ![b,u] → ∀ (P : Place k), P.Regular u → ∀ m, P.PoleOfOrder b m → ℓ ∣ m
  complete : ∀ (k : Type) [Field k] [Finite k] [CharP k p] (b u : RatFunc k),
    ¬ IsConstant u → InPrimePolyRing p b u → Φ.Realize ![b,u]

theorem isPolePredicate_toMathlib_iff {p ℓ : ℕ} [Fact p.Prime] {φ : BinaryFormula} :
    IsPolePredicate p ℓ φ.toMathlib ↔ Fpt.IsPolePredicate p ℓ φ := by
  constructor
  · intro h
    exact ⟨h.prime,h.modulus,
      fun k _ _ _ b u hb => h.sound k b u ((φ.realize_toMathlib _).2 hb),
      fun k _ _ _ b u hu hb => (φ.realize_toMathlib _).1 (h.complete k b u hu hb)⟩
  · intro h
    exact ⟨φ.toMathlib_isExistential,h.prime,h.modulus,
      fun k _ _ _ b u hb => h.sound k b u ((φ.realize_toMathlib _).1 hb),
      fun k _ _ _ b u hu hb => (φ.realize_toMathlib _).2 (h.complete k b u hu hb)⟩

/-- Theorem 1.1 under the pole-predicate hypothesis, with both the input
and output formulas in the ordinary first-order language of rings. -/
theorem poleReduction {p ℓ : ℕ} [Fact p.Prime] {Φ : Language.ring.Formula (Fin 2)}
    (hΦ : IsPolePredicate p ℓ Φ) :
    ∃ φ : Language.ring.Formula (Fin 2), φ.IsExistential ∧
      ∀ (k : Type) [Field k] [Finite k] [CharP k p] (x u : RatFunc k),
        φ.Realize ![x,u] ↔ InPolyRing x u := by
  obtain ⟨ψ,hψ⟩ := exists_presentation.{0} hΦ.existential
  have hψ' : Fpt.IsPolePredicate p ℓ ψ :=
    ⟨hΦ.prime,hΦ.modulus,
      fun k _ _ _ b u hb => hΦ.sound k b u ((hψ (RatFunc k) _).1 hb),
      fun k _ _ _ b u hu hb => (hψ (RatFunc k) _).2 (hΦ.complete k b u hu hb)⟩
  obtain ⟨φ,hφ⟩ := Fpt.poleReduction p ℓ ψ hψ'
  exact ⟨φ.toMathlib,φ.toMathlib_isExistential,
    fun k _ _ _ x u => (φ.realize_toMathlib _).trans (hφ k x u)⟩

end Fpt.MathlibLanguage
