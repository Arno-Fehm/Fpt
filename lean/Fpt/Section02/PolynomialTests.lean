import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Finite-field polynomial divisibility used for the complete directions of
the depth and height bounds. The Frobenius iterates in k[T]/(D) repeat. This
handles repeated factors of D without passing to its splitting field. -/
namespace Fpt

open Polynomial
variable {k : Type*} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem divides_frobenius_difference_power {D : Polynomial k} (hne : D ≠ 0) (N : ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ D ∣ ((X : Polynomial k) ^ p ^ a - X) ^ p ^ b := by
  classical
  let Y := AdjoinRoot.root D
  let : Finite (AdjoinRoot D) :=
    Finite.of_injective _ (AdjoinRoot.powerBasisAux hne).equivFun.injective
  let s := N + 1
  obtain ⟨i, j, hne', he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => Y ^ p ^ (s * t))
  wlog hij : i < j generalizing i j
  · exact this j i hne'.symm he.symm (by omega)
  refine ⟨s * (j-i), s*i, ?_, AdjoinRoot.mk_eq_zero.mp ?_⟩
  · have : 1 ≤ j-i := by omega
    exact (Nat.le_succ _).trans (by simpa [s] using Nat.mul_le_mul_left s this)
  · rw [sub_pow_char_pow, ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hij.le]
    simpa only [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] using he.symm

theorem primePolynomial_frob_comp (f : Polynomial (ZMod p)) (e : ℕ) :
    f.comp (X ^ p ^ e) = f ^ p ^ e := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [add_comp, ha, hb, add_pow_char_pow]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (p^e) n]
    rw [ZMod.pow_card_pow]

theorem divides_primePolynomial_frob (f : Polynomial (ZMod p)) (e : ℕ) :
    ((X : Polynomial (ZMod p)) ^ p ^ e - X) ∣ f ^ p ^ e - f := by
  let P := f.map (C : ZMod p →+* Polynomial (ZMod p))
  have h := sub_dvd_eval_sub (X ^ p ^ e) X P
  simp only [P, eval_map] at h
  change (X ^ p ^ e - X) ∣ f.comp (X ^ p ^ e) - f.comp X at h
  simpa only [comp_X, primePolynomial_frob_comp] using h

end Fpt
