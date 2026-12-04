import Fpt.Section03.CharThree.Formula
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Producing the two sign primes directly in k[r]. The parameter can be kept
in any prescribed zero congruence class away from the newly obtained prime. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial

private theorem second_order_dvd {R : Type*} [CommRing R] (f : R[X]) (x d : R) :
    d^2 ∣ f.eval (x+d)-f.eval x-d*f.derivative.eval x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hg
    use s+t
    simp only [eval_add,derivative_add]
    linear_combination hs+ht
  | monomial => rename_i n a
                induction n with
                | zero => simp
                | succ n ih =>
                  obtain ⟨v,hv⟩ := ih
                  have hdiv : d ∣ (monomial n a).eval (x+d)-(monomial n a).eval x :=
                    by simpa using sub_dvd_eval_sub (x+d) x (monomial n a)
                  obtain ⟨w,hw⟩ := hdiv
                  use x*v+w
                  rw [show monomial (n+1) a=monomial n a*X by simp]
                  simp only [eval_mul,eval_X,derivative_mul,derivative_X,mul_one,eval_add]
                  linear_combination x*hv+d*hw

variable {k : Type} [Field k]

private def signPolynomial (g : k[X]) : Polynomial k[X] := A (lambda (C g) X)

private theorem A_lambda_eval (g w : k[X]) : (signPolynomial g).eval w=A (lambda g w) := by
  simp [signPolynomial,A,lambda]

private theorem A_lambda_derivative (g w : k[X]) : (signPolynomial g).derivative.eval w =
    8*g^3*w^3*lambda g w := by
  simp [signPolynomial,A,lambda,derivative_pow]
  ring

variable [CharP k 3]

/-- Outside the divisors of m one obtains a monic prime with a simple zero
of the sign polynomial. The chosen w is still a multiple of m. -/
theorem exists_simple_sign_prime (g m : k[X]) (hg : g≠0) (hm : m≠0) (hb : A g≠0) :
    ∃ w P : k[X], P.Monic ∧ Irreducible P ∧ ¬P ∣ m ∧ m ∣ w ∧
      P ∣ A (lambda g w) ∧ ¬ P^2 ∣ A (lambda g w) := by
  let B := A g
  let N := m*g*B
  let w := N*B*X
  let q := 1 + N*X*w^3*(2*g^4+g^6*w^4)
  have hN : N≠0 := mul_ne_zero (mul_ne_zero hm hg) hb
  have hw : w≠0 := mul_ne_zero (mul_ne_zero hN hb) X_ne_zero
  have hnw : 0<w.natDegree := by
    rw [show w=N*B*X from rfl,natDegree_mul (mul_ne_zero hN hb) X_ne_zero,natDegree_X]
    omega
  have hd : (g^3*w^4).natDegree=3*g.natDegree+4*w.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ hg) (pow_ne_zero _ hw),natDegree_pow,natDegree_pow]
  have hl : (lambda g w).natDegree=3*g.natDegree+4*w.natDegree := by
    rw [lambda,natDegree_add_eq_right_of_natDegree_lt (by rw [hd]; omega),hd]
  have hA : (A (lambda g w)).natDegree=2*(lambda g w).natDegree := by
    rw [A,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,natDegree_pow,hl]; omega),natDegree_pow]
  have hB : B.natDegree≤2*g.natDegree := by
    apply natDegree_add_le_of_degree_le (by simp)
    simp [natDegree_pow]
  have he : A (lambda g w)=B*q := by dsimp only [q,w,B,A,lambda]; ring
  have hqu : ¬IsUnit q := by
    intro h
    have hlower : (B*q).natDegree ≤ B.natDegree+q.natDegree := natDegree_mul_le
    rw [← he,natDegree_eq_zero_of_isUnit h,add_zero,hA,hl] at hlower
    omega
  obtain ⟨P,hmon,hP,hpq⟩ := Polynomial.exists_monic_irreducible_factor q hqu
  have hPN : ¬P ∣ N := by
    intro hp
    have h : P ∣ q- N*X*w^3*(2*g^4+g^6*w^4) :=
      dvd_sub hpq (dvd_trans hp (by use X*w^3*(2*g^4+g^6*w^4); ring))
    have h1 : P ∣ 1 := by simpa [q] using h
    exact hP.not_isUnit (isUnit_of_dvd_one h1)
  have hmp : m ∣ N := ⟨g*B,by dsimp [N]; ring⟩
  have hgp : g ∣ N := ⟨m*B,by dsimp [N]; ring⟩
  have hbp : B ∣ N := ⟨m*g,mul_comm ..⟩
  have hpm : ¬P ∣ m := fun h => hPN (h.trans hmp)
  have hpg : ¬P ∣ g := fun h => hPN (h.trans hgp)
  have hpb : ¬P ∣ B := fun h => hPN (h.trans hbp)
  have hpH : P ∣ A (lambda g w) := he ▸ (dvd_mul_of_dvd_right hpq B)
  have hpw : ¬P ∣ w := by
    intro hp
    have hh : w ∣ A (lambda g w)-B := ⟨w^3*(2*g^4+g^6*w^4),by dsimp only [B,A,lambda]; ring⟩
    exact hpb (by simpa using dvd_sub hpH (hp.trans hh))
  have hpl : ¬P ∣ lambda g w := by
    intro hp
    have := dvd_sub hpH (dvd_pow hp (by decide : 2≠0))
    exact hP.not_isUnit (isUnit_of_dvd_one (by simpa [A] using this))
  have hNd : N ∣ w := ⟨B*X,by dsimp [w]; ring⟩
  by_cases hsq : P^2 ∣ A (lambda g w)
  · let w' := w+P*N
    let D := 8*g^3*w^3*lambda g w
    have hre : P^2 ∣ A (lambda g w')-A (lambda g w)-P*N*D := by
      apply dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right P N) 2)
      simpa only [A_lambda_eval,A_lambda_derivative,w',D] using second_order_dvd (signPolynomial g) w (P*N)
    have hp' : P ∣ A (lambda g w') := by
      have ht := sub_dvd_eval_sub w' w (signPolynomial g)
      rw [A_lambda_eval,A_lambda_eval,show w'-w=P*N by dsimp [w']; ring] at ht
      simpa using dvd_add ((dvd_mul_right P N).trans ht) hpH
    have h8 : (8:k[X]) = -1 := by linear_combination 3*(CharP.cast_eq_zero k[X] 3)
    have hd' : ¬P ∣ N*D := by
      dsimp [D]
      have hg3 : ¬P ∣ g^3 := fun hh => hpg (hP.prime.dvd_of_dvd_pow hh)
      have hw3 : ¬P ∣ w^3 := fun hh => hpw (hP.prime.dvd_of_dvd_pow hh)
      have hone : ¬ P ∣ 1 := fun hh => hP.not_isUnit (isUnit_of_dvd_one hh)
      simp only [hP.prime.dvd_mul,hPN,hg3,hw3,hpl,h8,dvd_neg,hone,or_self,not_false_eq_true]
    refine ⟨w',P,hmon,hP,hpm,hmp.trans (dvd_add hNd (dvd_mul_left N P)),hp',?_⟩
    intro hh
    have hs : P^2 ∣ P*(N*D) := by
      convert dvd_sub (dvd_sub hh hsq) hre using 1
      ring
    exact hd' ((mul_dvd_mul_iff_left hP.ne_zero).1 (by simpa [pow_two] using hs))
  · exact ⟨w,P,hmon,hP,hpm,hmp.trans hNd,hpH,hsq⟩

/-- At each of the two primes, the other parameter, its sign polynomial,
and the given multiplier m are units. -/
theorem exists_two_sign_primes (g m : k[X]) (hg : g≠0) (hm : m≠0) (hb : A g≠0) :
    ∃ w₁ w₂ P₁ P₂ : k[X], P₁.Monic ∧ P₂.Monic ∧ Irreducible P₁ ∧ Irreducible P₂ ∧ P₁≠P₂ ∧
      (P₁ ∣ A (lambda g w₁) ∧ ¬P₁^2 ∣ A (lambda g w₁)) ∧
      (P₂ ∣ A (lambda g w₂) ∧ ¬P₂^2 ∣ A (lambda g w₂)) ∧
      ¬P₁ ∣ m*g*lambda g w₂*A (lambda g w₂) ∧ ¬P₂ ∣ m*g*lambda g w₁*A (lambda g w₁) := by
  let B := m*g*A g
  have hB : B≠0 := mul_ne_zero (mul_ne_zero hm hg) hb
  obtain ⟨w₁,P₁,hm₁,hP₁,hB₁,_,h₁,h₁'⟩ := exists_simple_sign_prime g B hg hB hb
  have hA₁ : A (lambda g w₁)≠0 := fun h => h₁' (h ▸ dvd_zero _)
  have hl₁ : lambda g w₁≠0 := by
    rintro h
    exact hP₁.not_isUnit (isUnit_of_dvd_one (by simpa [A,h] using h₁))
  let C := m*g*lambda g w₁*A (lambda g w₁)
  have hC : C≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hm hg) hl₁) hA₁
  obtain ⟨w₂,P₂,hm₂,hP₂,hM₂,hw₂,h₂,h₂'⟩ := exists_simple_sign_prime g (P₁*C) hg (mul_ne_zero hP₁.ne_zero hC) hb
  have hdiff : P₁≠P₂ := by rintro rfl; exact hM₂ (dvd_mul_right _ _)
  refine ⟨w₁,w₂,P₁,P₂,hm₁,hm₂,hP₁,hP₂,hdiff,⟨h₁,h₁'⟩,⟨h₂,h₂'⟩,?_,fun h => hM₂ (dvd_mul_of_dvd_right h _)⟩
  have hPw : P₁ ∣ w₂ := (dvd_mul_right _ C).trans hw₂
  have hd : P₁ ∣ lambda g w₂-g := hPw.trans ⟨g^3*w₂^3,by unfold lambda; ring⟩
  have hdd : P₁ ∣ A (lambda g w₂)-A g :=
    hd.trans ⟨lambda g w₂+g,by unfold A; ring⟩
  have hmg : ¬P₁ ∣ m*g := fun h => hB₁ (dvd_mul_of_dvd_left h _)
  have hpg : ¬P₁ ∣ g := fun h => hmg (dvd_mul_of_dvd_right h _)
  have hAb : ¬P₁ ∣ A g := fun h => hB₁ (dvd_mul_of_dvd_right h _)
  have hl₂ : ¬P₁ ∣ lambda g w₂ := fun h => hpg (by simpa using dvd_sub h hd)
  have hA₂ : ¬P₁ ∣ A (lambda g w₂) := fun h => hAb (by simpa using dvd_sub h hdd)
  exact fun h => (hP₁.prime.dvd_mul.mp ((hP₁.prime.dvd_mul.mp h).resolve_right hA₂)).elim hmg hl₂

end
end Fpt.CharThree
