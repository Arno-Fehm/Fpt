import Fpt.Section02.Frobenius
import Fpt.Section02.FiberBounds
import Fpt.Section01.DepthLaws
import Fpt.Section02.PolynomialTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Section 2.2. The two pole tests use Frobenius powers. The large common
exponent for polynomial inputs is obtained in a finite quotient of the prime
polynomial ring. -/
namespace Fpt
open Polynomial
noncomputable section

variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula}
variable {k : Type} [Field k] [Finite k] [CharP k p]

def DepthGuard (p ℓ Q : ℕ) {k : Type} [Field k] (Φ : BinaryFormula) (x u : RatFunc k) : Prop :=
  IsConstant x ∨ IsConstant u ∨ ∃ a b c : ℕ,
    Q ≤ p ^ a ∧ p ≤ p ^ b ∧
    Φ.Holds ((g (p^a) u) ^ (ℓ * p^c) / g Q x) u ∧
    Φ.Holds ((g (p^b) x) ^ ℓ / (g (p^a) u) ^ epsilon p) u

theorem g_ne_zero_of_nonconstant {k : Type*} [Field k] {x : RatFunc k} (hx : ¬ IsConstant x)
    {Q : ℕ} (hQ : 1 < Q) : g Q x ≠ 0 := by
  intro he
  apply transcendental_of_nonconstant hx
  refine ⟨X^Q-X, FiniteField.X_pow_card_sub_X_ne_zero k hQ, ?_⟩
  simpa [g] using he

theorem IsPolePredicate.epsilon_le (h : IsPolePredicate p ℓ Φ) : epsilon p ≤ ℓ := by
  have hprime := h.prime.two_le
  unfold epsilon
  split <;> omega

omit [Finite k] in
/-- Evaluation at u sends a polynomial quotient to the indicated rational
quotient whenever the evaluated denominator is nonzero. -/
theorem primePolyRing_div_of_dvd (u : RatFunc k) {A B : Polynomial (ZMod p)} (hd : B ∣ A)
    (hne : B.eval₂ (ZMod.castHom (dvd_refl p) _) u ≠ 0) :
    InPrimePolyRing p (A.eval₂ (ZMod.castHom (dvd_refl p) _) u /
      B.eval₂ (ZMod.castHom (dvd_refl p) _) u) u := by
  obtain ⟨C, rfl⟩ := hd
  exact ⟨C, by rw [eval₂_mul, mul_div_cancel_left₀ _ hne]⟩

/-- The first implication of Proposition 2.8, including constant inputs. -/
theorem depthGuard_of_primePolyRing (hΦ : IsPolePredicate p ℓ Φ) (hQ : 1 < Q)
    {x u : RatFunc k} (hx : InPrimePolyRing p x u) : DepthGuard p ℓ Q Φ x u := by
  by_cases hc : IsConstant x
  · exact Or.inl hc
  by_cases hu : IsConstant u
  · exact Or.inr (Or.inl hu)
  obtain ⟨P, rfl⟩ := hx
  let ev := Polynomial.eval₂RingHom (ZMod.castHom (dvd_refl p) (RatFunc k)) u
  let D := P^Q-P
  have hD : D ≠ 0 := by
    intro h
    apply g_ne_zero_of_nonconstant hc hQ
    simpa [D, ev, g, eval₂_pow] using congrArg ev h
  obtain ⟨a, c, ha, h₁⟩ := divides_frobenius_difference_power (p := p) hD (max p Q)
  have hpow : max p Q ≤ p^a := ha.trans (Nat.le_of_lt (Nat.lt_pow_self hp.out.one_lt))
  have hQa := (Nat.le_max_right p Q).trans hpow
  have hpa := (Nat.le_max_left p Q).trans hpow
  refine Or.inr (Or.inr ⟨a, a, c, hQa, hpa, hΦ.complete k _ _ hu ?_, hΦ.complete k _ _ hu ?_⟩)
  · have hd : D ∣ (X^(p^a)-X)^(ℓ*p^c) := by
      rw [Nat.mul_comm, pow_mul]
      exact h₁.trans (dvd_pow_self _ hΦ.prime.ne_zero)
    have hn : ev D ≠ 0 := by simpa [D, ev, g, eval₂_pow] using g_ne_zero_of_nonconstant hc hQ
    simpa [g, D, ev, eval₂_pow] using primePolyRing_div_of_dvd u hd hn
  · have hd : (X^(p^a)-X)^(epsilon p) ∣ (P^(p^a)-P)^ℓ :=
      (pow_dvd_pow_of_dvd (divides_primePolynomial_frob P a) (epsilon p)).trans
        (pow_dvd_pow _ hΦ.epsilon_le)
    have hn : ev ((X^(p^a)-X)^(epsilon p)) ≠ 0 := by
      simpa [ev, g, eval₂_pow] using pow_ne_zero (epsilon p)
        (g_ne_zero_of_nonconstant hu (hQ.trans_le hQa))
    simpa [ev, g, eval₂_pow] using primePolyRing_div_of_dvd u hd hn

/-- The two fiber-size inequalities at the end of the depth argument are
incompatible. The extra four points in the geometric lower bounds are not
needed here. -/
theorem depth_counts_incompatible {Q q dx du : ℕ} (hQ : 25 ≤ Q) (hq : Q ≤ q)
    (hx : 0 < dx) (h₁ : (Q-4)*dx ≤ (q+1)*du) (h₂ : (q-4)*du ≤ 2*dx) : False := by
  have hs : 21 ≤ Q-4 := by omega
  have hq' : 2*(q+1) < (q-4)*(Q-4) := by
    calc
      2*(q+1) < (q-4)*21 := by omega
      _ ≤ (q-4)*(Q-4) := Nat.mul_le_mul_left _ hs
  have hcomp := (Nat.mul_le_mul_left (q-4) h₁).trans
    (show (q-4)*((q+1)*du) ≤ (q+1)*(2*dx) by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ h₂)
  have hne := Nat.mul_lt_mul_of_pos_right hq' hx
  nlinarith

def depthFormula (p ℓ Q : ℕ) (Φ : BinaryFormula) (F : EFormula (Fin 3))
    (C : EFormula (Fin 1)) : BinaryFormula :=
  let x : Term (Fin 2 ⊕ Fin 5) := MvPolynomial.X (.inl 0)
  let u : Term (Fin 2 ⊕ Fin 5) := MvPolynomial.X (.inl 1)
  let U : Term (Fin 2 ⊕ Fin 5) := MvPolynomial.X (.inr 0)
  let W : Term (Fin 2 ⊕ Fin 5) := MvPolynomial.X (.inr 1)
  let X' : Term (Fin 2 ⊕ Fin 5) := MvPolynomial.X (.inr 2)
  let d₁ : Term (Fin 2 ⊕ Fin 5) := MvPolynomial.X (.inr 3)
  let d₂ : Term (Fin 2 ⊕ Fin 5) := MvPolynomial.X (.inr 4)
  (C.call ![MvPolynomial.X 0]).disj ((C.call ![MvPolynomial.X 1]).disj
    (((F.call ![u^Q,U,u]).conj ((F.call ![U-u,W,u]).conj ((F.call ![x^p,X',u]).conj
      ((EFormula.atom (d₁*(x^Q-x)) (W^ℓ)).conj
        ((EFormula.atom (d₂*(U-u)^(epsilon p)) ((X'-x)^ℓ)).conj
          ((Φ.call ![d₁,u]).conj (Φ.call ![d₂,u]))))))).quantify))

omit hp in
theorem depthFormula_realize {F : EFormula (Fin 3)} {C : EFormula (Fin 1)}
    {R : Type*} [CommRing R] {x u : R} :
    (depthFormula p ℓ Q Φ F C).Holds x u ↔
      C.Realize ![x] ∨ C.Realize ![u] ∨ ∃ U W X' d₁ d₂ : R,
        F.Realize ![u^Q,U,u] ∧ F.Realize ![U-u,W,u] ∧ F.Realize ![x^p,X',u] ∧
        d₁*(x^Q-x) = W^ℓ ∧ d₂*(U-u)^(epsilon p) = (X'-x)^ℓ ∧
        Φ.Holds d₁ u ∧ Φ.Holds d₂ u := by
  unfold BinaryFormula.Holds depthFormula
  simp only [EFormula.realize_quantify, EFormula.realize_disj, EFormula.realize_conj,
    EFormula.realize_atom, realize_pair, realize_triple, realize_single]
  simp [Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, BinaryFormula.Holds]

/-- Lemma 2.7. The argument makes the nonzero denominators explicit when
the two inputs are nonconstant. -/
theorem depthFormula_iff (hQpow : IsPower p Q) (hQ : 1 < Q)
    {F : EFormula (Fin 3)} {C : EFormula (Fin 1)}
    (hF : IsDirectedFrob p F) (hC : DefinesConstants p C) (x u : RatFunc k) :
    (depthFormula p ℓ Q Φ F C).Holds x u ↔ DepthGuard p ℓ Q Φ x u := by
  rw [depthFormula_realize, hC k x, hC k u, DepthGuard]
  by_cases hx : IsConstant x
  · simp [hx]
  by_cases hu : IsConstant u
  · simp [hu]
  simp only [hx, hu, false_or, hF.nonconstant k _ _ _ hu]
  obtain ⟨s, rfl⟩ := hQpow
  have hden := g_ne_zero_of_nonconstant hx hQ
  constructor
  · rintro ⟨U,W,Z,d₁,d₂,⟨i,rfl⟩,⟨j,rfl⟩,⟨v,rfl⟩,hd₁,hd₂,h₁,h₂⟩
    have hs : p^s ≤ p^(s+i) := Nat.pow_le_pow_right hp.out.pos (by omega)
    have hv : p ≤ p^(1+v) := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hp.out.pos (show 1 ≤ 1+v by omega))
    refine ⟨s+i, 1+v, j, hs, hv, ?_, ?_⟩
    · have he : d₁ = (g (p^(s+i)) u)^(ℓ*p^j) / g (p^s) x := by
        apply (eq_div_iff hden).mpr
        simpa only [g, pow_add, pow_mul, Nat.mul_comm ℓ] using hd₁
      rwa [← he]
    · have hU := g_ne_zero_of_nonconstant hu (hQ.trans_le hs)
      have he : d₂ = (g (p^(1+v)) x)^ℓ / (g (p^(s+i)) u)^(epsilon p) := by
        apply (eq_div_iff (pow_ne_zero _ hU)).mpr
        simpa only [g, pow_add, pow_one, pow_mul] using hd₂
      rwa [← he]
  · rintro ⟨a,b,c,hsa,hpb,h₁,h₂⟩
    have hsa' := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hsa
    have hb : 1 ≤ b := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (by simpa using hpb)
    have hU := g_ne_zero_of_nonconstant hu (hQ.trans_le hsa)
    refine ⟨u^(p^a), (g (p^a) u)^(p^c), x^(p^b), _, _, ?_, ⟨c,rfl⟩, ?_, ?_, ?_, h₁, h₂⟩
    · exact ⟨a-s, by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hsa']⟩
    · refine ⟨b-1, ?_⟩
      rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hb]
    · change _ / g (p^s) x * g (p^s) x = _
      rw [div_mul_cancel₀ _ hden, ← pow_mul, Nat.mul_comm ℓ]
    · exact div_mul_cancel₀ _ (pow_ne_zero _ hU)

/-- In the affine-point proof one exceptional target value is discarded.
The two resulting inequalities still force the depth bound for Q ≥ 25. -/
theorem affine_depth_counts_incompatible {Q q dx du : ℕ} (hQ : 25 ≤ Q) (hq : Q ≤ q)
    (hx : 0 < dx) (h₁ : (Q-1)*dx ≤ (q+2)*du+4*dx)
    (h₂ : (q-1)*du ≤ 3*dx+4*du) : False := by
  have he : Q-1 = (Q-5)+4 := by omega
  have he' : q-1 = (q-5)+4 := by omega
  rw [he,Nat.add_mul] at h₁
  rw [he',Nat.add_mul] at h₂
  have hc₁ : (Q-5)*dx ≤ (q+2)*du := by omega
  have hc₂ : (q-5)*du ≤ 3*dx := by omega
  have hq' : 3*(q+2) < (q-5)*(Q-5) := calc
    3*(q+2) < (q-5)*20 := by omega
    _ ≤ (q-5)*(Q-5) := Nat.mul_le_mul_left _ (by omega)
  have hcomp := (Nat.mul_le_mul_left (q-5) hc₁).trans
    (show (q-5)*((q+2)*du) ≤ (q+2)*(3*dx) by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hc₂)
  have hne := Nat.mul_lt_mul_of_pos_right hq' hx
  nlinarith

/-- The reverse implication in Proposition 2.8, in the stronger form valid
for every available root of the nonconstant parameter. -/
theorem depthGuard_implies_root (hΦ : IsPolePredicate p ℓ Φ) (hQpow : IsPower p Q) (hQ : 25 ≤ Q)
    {x u : RatFunc k} {d : ℕ} (hu : ¬IsConstant u) (hd : HasRootAtDepth p u d)
    (hg : DepthGuard p ℓ Q Φ x u) : HasRootAtDepth p x d := by
  by_cases hx : IsConstant x
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨c,hc⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p^d)).surjective a
    change c^(p^d)=a at hc
    exact ⟨RatFunc.C c, by rw [← map_pow,hc]⟩
  obtain ⟨e,w,rfl,hmax,hsepu⟩ := separating_root (p := p) hu
  obtain ⟨b,z,rfl,_,hsepx⟩ := separating_root (p := p) hx
  have hde := hmax d hd
  by_contra hnr
  have hdb : b < d := lt_of_not_ge (fun h => hnr ((show HasRootAtDepth p (z^(p^b)) b from ⟨z,rfl⟩).lower h))
  obtain ⟨a,r,c,hqa,hpr,h₁,h₂⟩ := hg.resolve_left hx |>.resolve_left hu
  obtain ⟨s,rfl⟩ := hQpow
  have hs : 0 < s := by cases s <;> simp_all
  have ha : 0 < a := by
    cases a <;> simp_all
    omega
  have hr : 0 < r := by
    have hp' := hp.out.one_lt
    cases r <;> simp_all
    omega
  have hc₁ := first_fiber_bound hΦ hsepx (separating_nonconstant hsepu) hs
    (show 1 < p^a by omega) h₁
  have hc₂ := second_fiber_bound hΦ hsepx hsepu ha hr (hdb.trans_le hde) h₂
  have hz : height z ≠ 0 := fun h => separating_nonconstant hsepx ((height_eq_zero_iff z).mp h)
  exact affine_depth_counts_incompatible hQ hqa (Nat.pos_of_ne_zero hz) hc₁ hc₂

end
end Fpt
