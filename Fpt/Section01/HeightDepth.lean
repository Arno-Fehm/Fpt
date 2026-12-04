import Fpt.Section01.Notation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.EuclideanDomain

/-! The elementary height estimates and the existence of a last Frobenius
root for nonconstant rational functions in §1.2. -/
namespace Fpt
open Polynomial
noncomputable section
variable {k : Type*} [Field k]

theorem height_zero : height (0 : RatFunc k) = 0 := (height_eq_zero_iff _).mpr ⟨0, by simp⟩

/-- Cancellation in a fractional presentation can only decrease height. -/
theorem height_div_le (f d : Polynomial k) (hd : d ≠ 0) :
    height (algebraMap _ (RatFunc k) f / algebraMap _ (RatFunc k) d) ≤ max f.natDegree d.natDegree := by
  by_cases hf : f = 0
  · simp [hf, height_zero]
  · unfold height
    exact max_le_max (natDegree_le_of_dvd (RatFunc.num_div_dvd f hd) hf)
      (natDegree_le_of_dvd (RatFunc.denom_div_dvd f d) hd)

theorem height_mul_le (x y : RatFunc k) : height (x*y) ≤ height x + height y := by
  have hx : x*y = algebraMap _ _ (x.num*y.num) / algebraMap _ _ (x.denom*y.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [hx]
  apply (height_div_le _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)).trans
  unfold height
  apply max_le
  · exact (natDegree_mul_le).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..))
  · exact (natDegree_mul_le).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))

theorem height_add_le (x y : RatFunc k) : height (x+y) ≤ height x + height y := by
  have hx : x+y = algebraMap _ _ (x.num*y.denom+x.denom*y.num) / algebraMap _ _ (x.denom*y.denom) := by
    rw [map_add, map_mul, map_mul, map_mul, ← div_add_div, RatFunc.num_div_denom, RatFunc.num_div_denom]
    · exact RatFunc.algebraMap_ne_zero x.denom_ne_zero
    · exact RatFunc.algebraMap_ne_zero y.denom_ne_zero
  rw [hx]
  apply (height_div_le _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)).trans
  unfold height
  apply max_le
  · apply (natDegree_add_le _ _).trans (max_le _ _)
    · exact (natDegree_mul_le).trans (Nat.add_le_add (le_max_left ..) (le_max_right ..))
    · exact (natDegree_mul_le).trans (Nat.add_le_add (le_max_right ..) (le_max_left ..))
  · exact (natDegree_mul_le).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))

theorem height_pow (x : RatFunc k) (m : ℕ) : height (x^m) = m * height x := by
  classical
  have hd : x.denom ^ m ≠ 0 := pow_ne_zero _ x.denom_ne_zero
  have hcop : IsCoprime (x.num ^ m) (x.denom ^ m) := x.isCoprime_num_denom.pow
  have hunit := (gcd_isUnit_iff _ _).mpr hcop
  have hg : gcd (x.num ^ m) (x.denom ^ m) = 1 := by
    simpa using normalize_eq_one.mpr hunit
  have hm := (x.monic_denom.pow m).leadingCoeff
  have hw : x^m = algebraMap _ _ (x.num^m) / algebraMap _ _ (x.denom^m) := by
    rw [map_pow, map_pow, ← div_pow, RatFunc.num_div_denom]
  rw [height, hw, RatFunc.num_div, RatFunc.denom_div _ hd, hg]
  simp only [EuclideanDomain.div_one, hm, inv_one, map_one, one_mul, natDegree_pow, height]
  exact (mul_max_of_nonneg _ _ (Nat.zero_le m)).symm

theorem HasRootAtDepth.lower {p m n : ℕ} {x : RatFunc k} (h : HasRootAtDepth p x n) (hle : m ≤ n) :
    HasRootAtDepth p x m := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨y,rfl⟩ := h
  exact ⟨y^(p^q), by rw [← pow_mul, ← pow_add, Nat.add_comm]⟩

theorem HasRootAtDepth.zero (p : ℕ) (x : RatFunc k) : HasRootAtDepth p x 0 := ⟨x, by simp⟩

theorem HasRootAtDepth.height_bound {p n : ℕ} [Fact p.Prime] {x : RatFunc k}
    (h : HasRootAtDepth p x n) (hx : ¬IsConstant x) : p^n ≤ height x := by
  obtain ⟨y,rfl⟩ := h
  have hpos : height (y^(p^n)) ≠ 0 := fun h0 => hx ((height_eq_zero_iff _).mp h0)
  rw [height_pow] at hpos ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by intro hz; simp [hz] at hpos))

theorem separating_root {p : ℕ} [Fact p.Prime] {x : RatFunc k} (hx : ¬IsConstant x) :
    ∃ (d : ℕ) (y : RatFunc k), y ^ (p ^ d) = x ∧
      (∀ e, HasRootAtDepth p x e → e ≤ d) ∧ ¬ HasRootAtDepth p y 1 := by
  classical
  let d := Nat.findGreatest (HasRootAtDepth p x) (height x)
  have hroot : HasRootAtDepth p x d := Nat.findGreatest_spec (Nat.zero_le _) (.zero p x)
  have hmax (e : ℕ) (he : HasRootAtDepth p x e) : e ≤ d := by
    have he' : e ≤ p^e := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    exact Nat.le_findGreatest (he'.trans (he.height_bound hx)) he
  obtain ⟨y, hy⟩ := hroot
  refine ⟨d,y,hy,hmax,?_⟩
  rintro ⟨z,hz⟩
  have hx' : HasRootAtDepth p x (d+1) := ⟨z, by
    rw [pow_succ', pow_mul, ← hy]
    simpa using congrArg (fun t : RatFunc k => t^(p^d)) hz⟩
  exact (Nat.not_succ_le_self d) (hmax _ hx')

end
end Fpt
