import Fpt.Section01.Notation
import Mathlib.Algebra.CharP.Frobenius

/-! Algebraic part of the genus-zero Frobenius orbit criterion used from
Daans, Lemma 4.2, and Section 2.7 of the manuscript. -/
namespace Fpt

variable {R : Type*} [CommRing R]

def FrobOrbit (p : ℕ) (a b : R) : Prop := ∃ j : ℕ, b = a ^ (p ^ j)

def asEquivalent (p : ℕ) (a b : R) : Prop := ∃ y : R, a - b = y ^ p - y

def asH0 (Q : ℕ) {K : Type*} [Field K] (x : K) : K := 1 / g Q x
def asH1 (Q : ℕ) {K : Type*} [Field K] (x : K) : K := x / g Q x

variable {p : ℕ} [Fact p.Prime] [CharP R p]

omit [CharP R p] in
theorem asEquivalent_refl (a : R) : asEquivalent p a a :=
  ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

theorem asEquivalent_symm {a b : R} : asEquivalent p a b → asEquivalent p b a := by
  rintro ⟨z, hz⟩
  refine ⟨-z, ?_⟩
  have h := map_neg (frobenius R p) z
  change (-z) ^ p = -(z ^ p) at h
  rw [h]
  linear_combination -hz

theorem asEquivalent_trans {a b c : R} : asEquivalent p a b → asEquivalent p b c →
    asEquivalent p a c := by
  rintro ⟨w, hw⟩ ⟨z, hz⟩
  refine ⟨w + z, ?_⟩
  rw [add_pow_char]
  linear_combination hw + hz

theorem asEquivalent_frob_pow (a : R) (n : ℕ) : asEquivalent p (a ^ p ^ n) a := by
  induction n with
  | zero => simpa using asEquivalent_refl (p := p) a
  | succ n ih =>
    apply asEquivalent_trans (b := a ^ p ^ n) _ ih
    exact ⟨a ^ p ^ n, by rw [pow_succ, pow_mul]⟩

theorem asEquivalent_add {a b c d : R} : asEquivalent p a b → asEquivalent p c d →
    asEquivalent p (a+c) (b+d) := by
  rintro ⟨w, hw⟩ ⟨z, hz⟩
  exact ⟨w+z, by rw [add_pow_char]; linear_combination hw + hz⟩

theorem FrobOrbit.refl (p : ℕ) (a : R) : FrobOrbit p a a := ⟨0, by simp⟩

omit [Fact p.Prime] [CharP R p] in
theorem FrobOrbit.trans {a b c : R} (hab : FrobOrbit p a b) (hbc : FrobOrbit p b c) :
    FrobOrbit p a c := by
  obtain ⟨i, rfl⟩ := hab
  obtain ⟨j, rfl⟩ := hbc
  exact ⟨i+j, by rw [pow_add, pow_mul]⟩

variable {K : Type*} [Field K] [CharP K p]

@[simp] theorem g_frob (Q n : ℕ) (a : K) : g Q (a ^ p ^ n) = (g Q a) ^ p ^ n := by
  rw [g, g, sub_pow_char_pow, ← pow_mul, ← pow_mul, Nat.mul_comm Q]

@[simp] theorem asH0_frob (Q n : ℕ) (a : K) :
    asH0 Q (a ^ p ^ n) = asH0 Q a ^ p ^ n := by simp [asH0]

@[simp] theorem asH1_frob (Q n : ℕ) (a : K) :
    asH1 Q (a ^ p ^ n) = asH1 Q a ^ p ^ n := by simp [asH1, div_pow]

theorem FrobOrbit.asTests (Q : ℕ) {a b : K} (h : FrobOrbit p a b) :
    asEquivalent p (asH0 Q a) (asH0 Q b) ∧ asEquivalent p (asH1 Q a) (asH1 Q b) := by
  obtain ⟨j, rfl⟩ := h
  simp only [asH0_frob, asH1_frob]
  exact ⟨asEquivalent_symm (asEquivalent_frob_pow _ _), asEquivalent_symm (asEquivalent_frob_pow _ _)⟩

theorem Place.regular_constant {k : Type*} [Field k] [Finite k] (P : Place k)
    {x : RatFunc k} (hx : IsConstant x) : P.Regular x := by
  classical
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨a,rfl⟩ := hx
  by_contra! hn
  have hgt : 1 < P.val (RatFunc.C a) := lt_of_not_ge hn
  have hs := pow_lt_pow_right₀ hgt (Fintype.one_lt_card (α := k))
  have he : (RatFunc.C a : RatFunc k) ^ Fintype.card k = RatFunc.C a := by
    rw [← map_pow, FiniteField.pow_card]
  simp only [pow_one, ← map_pow, he, lt_self_iff_false] at hs

/-- An Artin–Schreier difference has pole order divisible by p. -/
theorem artinSchreier_pole_order {k : Type*} [Field k] (p : ℕ) (hp : 1 < p)
    (P : Place k) (z : RatFunc k) {m : ℕ} (h : P.PoleOfOrder (z^p-z) m) : p ∣ m := by
  have hm : 1 < P.val (z^p-z) := by rw [h.2]; simpa using h.1
  have hz : 1 < P.val z := by
    by_contra! hz
    apply hm.not_ge
    exact P.val.map_sub_le (by simpa using pow_le_one₀ (show 0 ≤ P.val z from zero_le) hz (n := p)) hz
  have h₁ := pow_lt_pow_right₀ hz hp
  have h₂ : P.val (z^p-z) = P.val z ^ p := by
    rw [P.val.map_sub_eq_of_lt_left (by simpa using h₁), map_pow]
  have he := congrArg WithZero.log (h.2.symm.trans h₂)
  have he' : (m : ℤ) = (p : ℤ) * WithZero.log (P.val z) := by
    simpa [nsmul_eq_mul] using he
  exact Int.natCast_dvd_natCast.mp ⟨_,he'⟩

theorem not_asEquivalent_of_pole {k : Type*} [Field k] {p m : ℕ} (hp : 1 < p)
    {P : Place k} {a b : RatFunc k} (ha : P.PoleOfOrder a m) (hb : P.Regular b)
    (hm : ¬p ∣ m) : ¬asEquivalent p a b := by
  rintro ⟨z,hz⟩
  have hgt : 1 < P.val a := by rw [ha.2]; simpa using ha.1
  apply hm (artinSchreier_pole_order p hp P z ?_)
  rw [← hz]
  exact ⟨ha.1, (P.val.map_sub_eq_of_lt_left (hb.trans_lt hgt)).trans ha.2⟩

end Fpt
