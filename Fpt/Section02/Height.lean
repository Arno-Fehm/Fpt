import Fpt.Section02.Depth
import Fpt.Section02.PolynomialHeights
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Algebraic.Basic

/-! Section 2.3. Field-element coding of the integer bound is introduced
later, in the arithmetic subsection. -/
namespace Fpt
open Polynomial
noncomputable section

variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula}
variable {k : Type} [Field k] [Finite k] [CharP k p]

def HeightBound (p ℓ Q : ℕ) {k : Type} [Field k] (Φ : BinaryFormula) (C : ℕ)
    (x u : RatFunc k) : Prop :=
  ¬ IsConstant u ∧ DepthGuard p ℓ Q Φ x u ∧ ∃ a b : ℕ,
    Q ≤ p^a ∧ p^a ≤ C ∧
    Φ.Holds ((g (p^a) u)^(ℓ*p^b) / g Q (x^p+u)) u

omit hp [Finite k] [CharP k p] in
theorem HeightBound.mono {C C' : ℕ} {x u : RatFunc k} (h : HeightBound p ℓ Q Φ C x u)
    (hCC' : C ≤ C') : HeightBound p ℓ Q Φ C' x u := by
  obtain ⟨hu, hd, a, b, h₁, h₂, ht⟩ := h
  exact ⟨hu, hd, a, b, h₁, h₂.trans hCC', ht⟩

omit [Finite k] in
theorem primePolyEval_injective {u : RatFunc k} (hu : ¬IsConstant u) :
    Function.Injective (Polynomial.eval₂RingHom (ZMod.castHom (dvd_refl p) (RatFunc k)) u) := by
  let i := ZMod.castHom (dvd_refl p) k
  have hi : RatFunc.C.comp i = ZMod.castHom (dvd_refl p) (RatFunc k) :=
    Subsingleton.elim _ _
  intro f g hfg
  apply Polynomial.map_injective i i.injective
  apply transcendental_iff_injective.mp (transcendental_of_nonconstant hu)
  simpa [aeval_def, eval₂_map, hi] using hfg

/-- The complete direction of Proposition 2.10. -/
theorem heightBound_of_primePolyRing (hΦ : IsPolePredicate p ℓ Φ) (hQ : 1 < Q)
    {x u : RatFunc k} (hu : ¬ IsConstant u) (hx : InPrimePolyRing p x u) :
    ∃ N : ℕ, ∀ C ≥ N, HeightBound p ℓ Q Φ C x u := by
  have hDepth := depthGuard_of_primePolyRing hΦ hQ hx
  obtain ⟨P, rfl⟩ := hx
  let ev := Polynomial.eval₂RingHom (ZMod.castHom (dvd_refl p) (RatFunc k)) u
  let B : Polynomial (ZMod p) := P^p + X
  let D := B^Q-B
  have hB : B.natDegree ≠ 0 := by
    intro hn
    have hz := derivative_of_natDegree_zero hn
    simp [B, derivative_pow] at hz
  have hD : D ≠ 0 := by
    intro h
    have hn := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    rw [natDegree_pow] at hn
    have := Nat.mul_lt_mul_of_pos_right hQ (Nat.pos_of_ne_zero hB)
    omega
  obtain ⟨a, b, ha, hd⟩ := divides_frobenius_difference_power (p := p) hD Q
  have hQa : Q ≤ p^a := ha.trans (Nat.le_of_lt (Nat.lt_pow_self hp.out.one_lt))
  refine ⟨p^a, fun C hC ↦ ⟨hu, hDepth, a, b, hQa, hC, hΦ.complete k _ _ hu ?_⟩⟩
  have hnum : D ∣ (X^(p^a)-X)^(ℓ*p^b) := by
    rw [Nat.mul_comm, pow_mul]
    exact hd.trans (dvd_pow_self _ hΦ.prime.ne_zero)
  have hden : ev D ≠ 0 := by
    intro hz
    apply hD
    exact primePolyEval_injective (p := p) hu (hz.trans (map_zero ev).symm)
  simpa [D, B, ev, g, eval₂_pow] using primePolyRing_div_of_dvd u hnum hden

/-- The arithmetic at the last step of the height bound. -/
theorem height_from_fiber_counts {Q q C hx hB hu : ℕ} (hQ : 25 ≤ Q)
    (h₁ : Q ≤ q) (h₂ : q ≤ C) (h₃ : (Q-4)*hB ≤ (q+1)*hu)
    (h₄ : hx ≤ hB+hu) : hx ≤ C*hu := by
  have hc : q+1+(Q-4) ≤ (Q-4)*C := by
    have hmin : 2 ≤ Q-4 := by omega
    have hc1 : q+1 ≤ (C-1)* (Q-4) := calc
      q+1 ≤ (C-1)*2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hmin
    have he : C-1+1 = C := by omega
    calc
      q+1+(Q-4) ≤ (C-1)*(Q-4)+(Q-4) := by omega
      _ = (Q-4)*C := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, he, Nat.mul_comm]
  have hBhu : (Q-4)*(hB + hu) ≤ ((q+1)+(Q-4))*hu := by
    rw [Nat.mul_add, Nat.add_mul]
    omega
  have h := (Nat.mul_le_mul_left (Q-4) h₄).trans (hBhu.trans (Nat.mul_le_mul_right hu hc))
  rw [Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- The second assertion of Proposition 2.10. The depth is stated for every
existing root of u, so downstream proofs can use a chosen separating root. -/
theorem heightBound_sound (hΦ : IsPolePredicate p ℓ Φ) (hQpow : IsPower p Q) (hQ : 25 ≤ Q)
    {C d : ℕ} {x u : RatFunc k} (hb : HeightBound p ℓ Q Φ C x u) (hd : HasRootAtDepth p u d) :
    HasRootAtDepth p x d ∧ height x ≤ C*height u := by
  obtain ⟨hu,hD,a,c,hqa,hC,hguard⟩ := hb
  refine ⟨depthGuard_implies_root hΦ hQpow hQ hu hd hD,?_⟩
  obtain ⟨e,w,rfl,_,hw⟩ := separating_root (p := p) hu
  obtain ⟨y,rfl⟩ := depthGuard_implies_root hΦ hQpow hQ hu (show HasRootAtDepth p (w^p^e) e from ⟨w,rfl⟩) hD
  let B := y^p+w
  have hB : ¬HasRootAtDepth p B 1 := by
    rintro ⟨z,hz⟩
    apply hw ⟨z-y,?_⟩
    simp only [pow_one] at hz ⊢
    rw [sub_pow_char,hz]
    simp [B]
  have he : (y^(p^e))^p + w^(p^e) = B^(p^e) := by
    unfold B
    rw [add_pow_char_pow,← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [he] at hguard
  obtain ⟨s,rfl⟩ := hQpow
  have hs : 0 < s := by cases s <;> simp_all
  have hc := first_fiber_bound hΦ hB (separating_nonconstant hw) hs
    (show 1 < p^a by omega) hguard
  have hcoeff : p^s-1 = (p^s-5)+4 := by omega
  rw [hcoeff,Nat.add_mul] at hc
  have hsmall : (p^s-5)*height B ≤ (p^a+2)*height w := by omega
  have hnum : p^a+2 ≤ (p^s-5)*(C-1) := calc
    p^a+2 ≤ 2*(C-1) := by omega
    _ ≤ (p^s-5)*(C-1) := Nat.mul_le_mul_right _ (by omega)
  have hcomp := hsmall.trans (Nat.mul_le_mul_right (height w) hnum)
  rw [Nat.mul_assoc] at hcomp
  have hcB := Nat.le_of_mul_le_mul_left hcomp (by omega)
  have h₁ : height y ≤ height (y^p) := by
    rw [height_pow]; exact Nat.le_mul_of_pos_left _ hp.out.pos
  have h₂ : height (y^p) ≤ height B + height w := by
    simpa [B] using height_sub_le B w
  have hsum : height y ≤ C*height w := calc
    height y ≤ height B + height w := h₁.trans h₂
    _ ≤ (C-1)*height w+height w := Nat.add_le_add_right hcB _
    _ = C*height w := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ C)]
  rw [height_pow,height_pow,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hsum

end
end Fpt
