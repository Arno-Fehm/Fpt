import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Fpt.References.PrincipalUnits
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Polynomial.Basic

/-! Polynomial congruences used in Section 2.6, following the proof of
Proposition 5.32 of Pasten. We prove identities with the indeterminate
specialized to any element of a commutative ring, including the indeterminate
of the polynomial ring itself. -/

namespace Fpt.Pasten
open scoped BigOperators
variable {R : Type*} [CommRing R] {ι : Type*}

/-- The polynomial called (f_*), with digits `a` over the finite support `s`. -/
def packedProduct (t : R) (s : Finset ι) (a d : ι → ℕ) : R :=
  ∏ i ∈ s, (1 + t ^ (d i)) ^ (a i)

private theorem linear_mul (y : R) (hy : y^2 = 0) (a b : R) :
    (1 + y*a) * (1 + y*b) = 1 + y*(a+b) := by
  linear_combination (a*b)*hy

private theorem linear_pow (y : R) (hy : y^2 = 0) (a : R) (n : ℕ) :
    (1+y*a)^n = 1+y*((n:R)*a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, linear_mul y hy, Nat.cast_succ]; ring

private theorem linear_prod (s : Finset ι) (c : ι → R) (y : R) (hy : y^2 = 0) :
    ∏ i ∈ s, (1 + y * c i) = 1 + y * ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, linear_mul y hy]

/-- The congruence at the origin, modulo (T^{2β}). -/
theorem second_congruence (t : R) (s : Finset ι) (a d : ι → ℕ) (β : ℕ) :
    t^(2*β) ∣ packedProduct t s a (fun i => β + d i) -
      (1 + t^β * ∑ i ∈ s, (a i : R)*t^(d i)) := by
  classical
  let I : Ideal R := Ideal.span {t^(2*β)}
  let π := Ideal.Quotient.mk I
  have hy : (π t^β)^2 = 0 := by
    rw [← pow_mul, Nat.mul_comm β, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp
  change π _ = π _
  simp only [packedProduct, map_prod, map_pow, map_add, map_one, map_mul, map_sum,
    map_natCast, pow_add, linear_pow _ hy]
  exact linear_prod s _ _ hy

/-- The congruence on the group of (M)-th roots of unity. Each exponent is
matched modulo (M) to a characteristic power before combining the digits. -/
theorem first_congruence (p : ℕ) [Fact p.Prime] [CharP R p] (t : R)
    (s : Finset ι) (a d e : ι → ℕ) (M : ℕ)
    (he : ∀ i ∈ s, p^(e i) ≡ d i [MOD M]) :
    t^M - 1 ∣ (1+t)^(∑ i ∈ s, p^(e i) * a i) - packedProduct t s a d := by
  classical
  let I : Ideal R := Ideal.span {t^M-1}
  let π := Ideal.Quotient.mk I
  have hM : π t ^ M = 1 := by
    rw [← map_pow, ← map_one π]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mpr (Ideal.mem_span_singleton_self _)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp
  change π _ = π _
  rw [← Finset.prod_pow_eq_pow_sum]
  simp only [packedProduct, map_prod, pow_mul, add_pow_char_pow, one_pow, map_pow, map_add, map_one]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_eq_pow_of_modEq (he i hi) hM]

/-- Lemma 2.25 in full. In fact the bound (m≥ν) suffices: the Frobenius
product works even if the chosen exponents coincide. -/
theorem packed_congruences {p : ℕ} [hp : Fact p.Prime] (f : Polynomial (ZMod p))
    {β : ℕ} (hb : β ≡ 1 [MOD lambda p]) :
    ∃ fStar : Polynomial (ZMod p),
      Polynomial.X^(2*β) ∣ fStar - (1+Polynomial.X^β * f.comp (Polynomial.X^(lambda p))) ∧
      ∀ m : ℕ, nu p ≤ m → ∃ N : ℕ,
      Polynomial.X^((rho p)^m)-1 ∣ (1+Polynomial.X)^N-fStar := by
  let a := fun i : ℕ => (f.coeff i).val
  let d := fun i : ℕ => β + lambda p * i
  refine ⟨packedProduct Polynomial.X f.support a d,?_,?_⟩
  · have he : (∑ i ∈ f.support, (a i : Polynomial (ZMod p)) * Polynomial.X^(lambda p*i))
        = f.comp (Polynomial.X^(lambda p)) := by
      rw [Polynomial.comp_eq_sum_left]
      apply Finset.sum_congr rfl
      intro i _
      have hC : (a i : Polynomial (ZMod p)) = Polynomial.C (f.coeff i) := by
        rw [← map_natCast Polynomial.C, ZMod.natCast_zmod_val]
      rw [hC,pow_mul]
    rw [← he]
    exact second_congruence _ _ _ _ _
  · intro m hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    have hd (i : ℕ) : d i ≡ 1 [MOD lambda p] := by
      simpa [d,Nat.ModEq] using hb
    choose e he using fun i => exists_power_mod hp.out k (d i) (hd i)
    exact ⟨_, first_congruence p _ _ a d e _ (fun i _ => he i)⟩

end Fpt.Pasten
