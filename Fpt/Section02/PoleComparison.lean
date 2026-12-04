import Fpt.References.Daans

/-! The local pole-order comparison in the proof of Proposition 2.30. -/
namespace Fpt
open Polynomial
variable {k : Type*} [Field k]
noncomputable section

theorem Place.regular_eval [Finite k] (P : Place k) {u : RatFunc k}
    (hu : P.Regular u) (f : Polynomial k) : P.Regular (aeval u f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact P.val.map_add_le hf hg
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    change P.val (RatFunc.C c * u ^ n) ≤ 1
    rw [map_mul, map_pow]
    exact (mul_le_mul' (P.regular_constant ⟨c,rfl⟩) (pow_le_one₀ zero_le hu)).trans (by simp)

theorem Place.PoleOfOrder.one_lt {P : Place k} {R : RatFunc k} {n : ℕ}
    (hR : P.PoleOfOrder R n) : 1 < P.val R := by
  rw [hR.2, WithZero.one_lt_exp_iff]
  exact_mod_cast hR.1

theorem Place.PoleOfOrder.pow {P : Place k} {R : RatFunc k} {n q : ℕ}
    (hR : P.PoleOfOrder R n) (hq : 0 < q) : P.PoleOfOrder (R ^ q) (n*q) := by
  refine ⟨Nat.mul_pos hR.1 hq, ?_⟩
  rw [map_pow, hR.2, ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem Place.PoleOfOrder.dvd_of_power {P : Place k} {x : RatFunc k} {n q : ℕ}
    (hR : P.PoleOfOrder (x ^ q) n) : q ∣ n := by
  have h := congrArg WithZero.log hR.2
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul, WithZero.log_exp] at h
  exact_mod_cast (show (q : ℤ) ∣ (n : ℤ) from ⟨_, h.symm⟩)

theorem Place.PoleOfOrder.add_regular {P : Place k} {R y : RatFunc k} {n : ℕ}
    (hR : P.PoleOfOrder R n) (hy : P.Regular y) : P.PoleOfOrder (y + R) n :=
  ⟨hR.1, (P.val.map_add_eq_of_lt_right (hy.trans_lt hR.one_lt)).trans hR.2⟩

theorem Place.PoleOfOrder.sub_lower {P : Place k} {a b : RatFunc k} {n m : ℕ}
    (ha : P.PoleOfOrder a n) (hb : P.PoleOfOrder b m) (hlt : m < n) :
    P.PoleOfOrder (a - b) n := by
  refine ⟨ha.1, (P.val.map_sub_eq_of_lt_left ?_).trans ha.2⟩
  rw [hb.2, ha.2, WithZero.exp_lt_exp]
  exact_mod_cast hlt

theorem Place.PoleOfOrder.lower_sub {P : Place k} {a b : RatFunc k} {n m : ℕ}
    (ha : P.PoleOfOrder a n) (hb : P.PoleOfOrder b m) (hlt : m < n) :
    P.PoleOfOrder (b - a) n := by
  refine ⟨ha.1, (P.val.map_sub_eq_of_lt_right ?_).trans ha.2⟩
  rw [hb.2, ha.2, WithZero.exp_lt_exp]
  exact_mod_cast hlt

/-- A pole of order p^d cannot cancel the (p+1)st power of an arbitrary x. -/
theorem Place.one_lt_power_add {p d : ℕ} [Fact p.Prime] {P : Place k} {R : RatFunc k}
    (hR : P.PoleOfOrder R (p^d)) (x : RatFunc k) : 1 < P.val (x^(p+1) + R) := by
  have hp := (Fact.out : p.Prime)
  have hcop : Nat.Coprime (p+1) (p^d) := (show Nat.Coprime (p+1) p by simp [Nat.Coprime]).pow_right d
  have hnd : ¬ (p+1) ∣ p^d := fun h => by have := hcop.eq_one_of_dvd h; have := hp.pos; omega
  rcases lt_trichotomy (P.val (x^(p+1))) (P.val R) with h|h|h
  · rw [P.val.map_add_eq_of_lt_right h]
    exact hR.one_lt
  · exact False.elim (hnd (Place.PoleOfOrder.dvd_of_power (P := P) ⟨hR.1,h.trans hR.2⟩))
  · rw [P.val.map_add_eq_of_lt_left h]
    exact hR.one_lt.trans h

/-- At a regular place of u where R has order p^d, a Frobenius relation
between x^(p+1)+R and f(u)^(p+1)+R forces their equality. -/
theorem rigidity_at_pole {p d : ℕ} [Fact p.Prime] [CharP k p] [Finite k]
    {P : Place k} {u R : RatFunc k} (hu : P.Regular u) (hR : P.PoleOfOrder R (p^d))
    (x : RatFunc k) (f : Polynomial k)
    (ho : FrobOrbit p (x^(p+1)+R) ((aeval u f)^(p+1)+R) ∨
      FrobOrbit p ((aeval u f)^(p+1)+R) (x^(p+1)+R)) :
    x^(p+1) = (aeval u f)^(p+1) := by
  have hp := (Fact.out : p.Prime)
  have hreg : P.Regular ((aeval u f)^(p+1)) := by
    unfold Place.Regular
    rw [map_pow]
    exact pow_le_one₀ zero_le (P.regular_eval hu f)
  have hw := hR.add_regular hreg
  have nodvd (j : ℕ) : ¬ (p+1) ∣ (p^d * p^j) := by
    rw [← pow_add]
    have hc : Nat.Coprime (p+1) (p^(d+j)) := (show Nat.Coprime (p+1) p by simp [Nat.Coprime]).pow_right _
    intro h
    have := hc.eq_one_of_dvd h
    have := hp.pos
    omega
  have growth {j : ℕ} (hj : 0 < j) : p^d < p^d * p^j :=
    lt_mul_of_one_lt_right (pow_pos hp.pos _) (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hj))
  rcases ho with ⟨j, hj⟩ | ⟨j, hj⟩
  · cases j with
    | zero => simpa using hj.symm
    | succ j =>
      rw [add_pow_char_pow] at hj
      have he : (x^(p^(j+1)))^(p+1) = ((aeval u f)^(p+1)+R) - R^(p^(j+1)) := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        exact eq_sub_of_add_eq hj.symm
      have hh := (hR.pow (pow_pos hp.pos (j+1))).lower_sub hw (growth (Nat.succ_pos _))
      rw [← he] at hh
      exact False.elim (nodvd _ hh.dvd_of_power)
  · cases j with
    | zero => simpa using hj
    | succ j =>
      have he : x^(p+1) = ((aeval u f)^(p+1)+R)^(p^(j+1)) - R := eq_sub_of_add_eq hj
      have hh := (hw.pow (pow_pos hp.pos (j+1))).sub_lower hR (growth (Nat.succ_pos _))
      rw [← he] at hh
      exact False.elim (nodvd _ hh.dvd_of_power)

end
end Fpt
