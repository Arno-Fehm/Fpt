import Fpt.Section02.RationalExpressions

/-! Nested rational expressions admit the two-polynomial presentation in
Lemma 2.29. The conversion keeps every denominator condition, including the
inner conditions of iterated reciprocals. -/
namespace Fpt
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

inductive RationalTerm (p : ℕ)
  | poly (f : Polynomial (Polynomial (ZMod p)))
  | add (a b : RationalTerm p)
  | neg (a : RationalTerm p)
  | mul (a b : RationalTerm p)
  | inv (a : RationalTerm p)

namespace RationalTerm
variable {K : Type*} [Field K] [CharP K p]

def eval (u y : K) : RationalTerm p → K
  | .poly f => RationalExpression.valuePoly f u y
  | .add a b => a.eval u y + b.eval u y
  | .neg a => -a.eval u y
  | .mul a b => a.eval u y * b.eval u y
  | .inv a => (a.eval u y)⁻¹

def Defined (u y : K) : RationalTerm p → Prop
  | .poly _ => True
  | .add a b | .mul a b => a.Defined u y ∧ b.Defined u y
  | .neg a => a.Defined u y
  | .inv a => a.Defined u y ∧ a.eval u y ≠ 0

def clear : RationalTerm p → RationalExpression p
  | .poly f => ⟨f,1⟩
  | .add a b => ⟨a.clear.num*b.clear.denom + b.clear.num*a.clear.denom,a.clear.denom*b.clear.denom⟩
  | .neg a => ⟨-a.clear.num,a.clear.denom⟩
  | .mul a b => ⟨a.clear.num*b.clear.num,a.clear.denom*b.clear.denom⟩
  | .inv a => ⟨a.clear.denom^2,a.clear.denom*a.clear.num⟩

/-- A cleared expression is defined at exactly the same substitutions as
the original syntax, and its value agrees at each such substitution. -/
theorem clear_correct (u y : K) (a : RationalTerm p) :
    (a.clear.Defined u y ↔ a.Defined u y) ∧
      (a.Defined u y → a.clear.value u y = a.eval u y) := by
  let e := (eval₂RingHom (Fpt.primeEval u) y)
  induction a with
  | poly f => simp [clear,Defined,eval,RationalExpression.Defined,RationalExpression.value,
      RationalExpression.valuePoly]
  | add a b ha hb =>
    change (e (a.clear.denom*b.clear.denom) ≠ 0 ↔ a.Defined u y ∧ b.Defined u y) ∧
      (a.Defined u y ∧ b.Defined u y → e _ / e _ = _+_)
    have hd (s : RationalTerm p) : e s.clear.denom ≠ 0 ↔ s.clear.Defined u y := Iff.rfl
    constructor
    · rw [map_mul,mul_ne_zero_iff,hd,hd,ha.1,hb.1]
    · rintro ⟨h₁,h₂⟩
      rw [← ha.2 h₁,← hb.2 h₂]
      change e (a.clear.num*b.clear.denom+b.clear.num*a.clear.denom) /
        e (a.clear.denom*b.clear.denom) = e a.clear.num / e a.clear.denom + e b.clear.num / e b.clear.denom
      rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ ((hd a).mpr (ha.1.mpr h₁)) ((hd b).mpr (hb.1.mpr h₂))]
      ring
  | neg a ha =>
    refine ⟨ha.1,?_⟩
    intro h
    rw [show (RationalTerm.neg a).eval u y = -a.eval u y from rfl,← ha.2 h]
    change e (-a.clear.num) / e a.clear.denom = -(e a.clear.num / e a.clear.denom)
    rw [map_neg,neg_div]
  | mul a b ha hb =>
    constructor
    · change e (a.clear.denom*b.clear.denom) ≠ 0 ↔ a.Defined u y ∧ b.Defined u y
      rw [map_mul,mul_ne_zero_iff]
      exact and_congr ha.1 hb.1
    · rintro ⟨h₁,h₂⟩
      change e (a.clear.num*b.clear.num) / e (a.clear.denom*b.clear.denom) = a.eval u y * b.eval u y
      rw [← ha.2 h₁,← hb.2 h₂,map_mul,map_mul]
      exact (div_mul_div_comm ..).symm
  | inv a ha =>
    have h (h₁ : a.Defined u y) : a.eval u y = e a.clear.num / e a.clear.denom := (ha.2 h₁).symm
    constructor
    · change e (a.clear.denom*a.clear.num) ≠ 0 ↔ a.Defined u y ∧ a.eval u y ≠ 0
      rw [map_mul,mul_ne_zero_iff]
      constructor
      · rintro ⟨hd,hn⟩
        exact ⟨ha.1.mp hd,by rw [h (ha.1.mp hd)]; exact div_ne_zero hn hd⟩
      · rintro ⟨hd,hn⟩
        rw [h hd] at hn
        exact ⟨ha.1.mpr hd,(div_ne_zero_iff.mp hn).1⟩
    · rintro ⟨hd,hn⟩
      change e (a.clear.denom^2) / e (a.clear.denom*a.clear.num) = (a.eval u y)⁻¹
      rw [h hd,inv_div,map_mul,map_pow,pow_two]
      exact mul_div_mul_left _ _ (show e a.clear.denom ≠ 0 from ha.1.mpr hd)

end RationalTerm
end
end Fpt
