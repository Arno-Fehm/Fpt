import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic

/-! The curve case of the Weil point-count estimate in the form needed
for Frobenius selection. The argument uses exactly the finite multiset
of weight-one eigenvalues present in the formal Weil conjectures. -/
namespace Fpt.Rosen
noncomputable section

private theorem bound_eigenvalues (q m : ℕ) (A : Multiset ℂ)
    (h : ∀ z ∈ A, ‖z‖=Real.sqrt q) :
    ‖(A.map (fun z => z^(2*m))).sum‖ ≤ (A.card : ℝ)*(q:ℝ)^m := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons z A ih =>
    have hz := h z (Multiset.mem_cons_self ..)
    have rest := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    have hn : ‖z^(2*m)‖=(q:ℝ)^m := by rw [norm_pow,hz,pow_mul,Real.sq_sqrt (Nat.cast_nonneg q)]
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ‖z^(2*m)‖+‖(A.map (fun a => a^(2*m))).sum‖ := norm_add_le .. 
      _ ≤ (q:ℝ)^m + (A.card:ℝ)*(q:ℝ)^m := add_le_add hn.le rest
      _ = _ := by ring

/-- The Hasse–Weil lower bound follows from the actual complex
point-count identity and the Weil absolute values of the middle
eigenvalues. Even degrees are the ones required by the common twist. -/
theorem weil_curve_lower_even (q m count : ℕ) (A : Multiset ℂ)
    (absolute : ∀ z ∈ A, ‖z‖=Real.sqrt q)
    (trace : (count : ℂ) = (q:ℂ)^(2*m)+1-(A.map (fun z => z^(2*m))).sum) :
    q^(2*m)+1 ≤ count + A.card*q^m := by
  have norm := bound_eigenvalues q m A absolute
  have sub : (A.map (fun z => z^(2*m))).sum=(q:ℂ)^(2*m)+1-count := by linear_combination trace
  have re := (Complex.re_le_norm ((A.map (fun z => z^(2*m))).sum)).trans norm
  rw [sub] at re
  have rq : ((q:ℂ)^(2*m)).re=(q:ℝ)^(2*m) := by
    norm_cast
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.natCast_re,rq] at re
  exact_mod_cast (show (q:ℝ)^(2*m)+1≤(count:ℝ)+(A.card:ℝ)*(q:ℝ)^m by linarith)

private theorem square_le_pow_two {m : ℕ} (hm : 4≤m) : m^2≤2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m h ih => rw [pow_succ 2 m]; nlinarith

/-- The Weil lower bound for an affine curve is eventually larger than
the full-degree point-extraction threshold, uniformly with respect to a
fixed bound for the boundary and for the middle Betti number. -/
theorem threshold_of_weil_lower {q m D bad betti boundary points : ℕ} (hq : 2≤q)
    (large : max 4 (D+betti+bad*D+boundary+2) ≤ m)
    (weil : q^(2*m)+1 ≤ points+betti*q^m+boundary) :
    ((m+1)*q^m+bad)*D < points := by
  have m4 : 4≤m := le_trans (le_max_left ..) large
  have bound : D+betti+bad*D+boundary+2≤m := le_trans (le_max_right ..) large
  have square : m^2≤q^m := (square_le_pow_two m4).trans (Nat.pow_le_pow_left hq m)
  let w := q^m
  have pos : 0<w := pow_pos (by omega : 0<q) _
  have raw : m*D+(D+betti+bad*D+boundary+1)<w := by
    calc
      _ < m*D+m := Nat.add_lt_add_left (by omega) _
      _ = m*(D+1) := by ring
      _ ≤ m*m := Nat.mul_le_mul_left _ (by omega)
      _ ≤ w := by simpa only [pow_two] using square
  have strong := Nat.mul_lt_mul_of_pos_right raw pos
  have bigBd : bad*D+boundary ≤ (bad*D+boundary)*w :=
    Nat.le_mul_of_pos_right _ pos
  have power : q^(2*m)=w*w := by rw [Nat.mul_comm 2 m,pow_mul,pow_two]
  rw [power] at weil
  change ((m+1)*w+bad)*D < points
  change w*w+1≤points+betti*w+boundary at weil
  nlinarith

/-- A bound for any degree, including odd degrees. The factor `q` in
the error term allows a single integral estimate for the square root
of `q^n`. -/
theorem threshold_of_weil_lower_degree {q n D bad betti boundary points : ℕ} (hq : 2 ≤ q)
    (large : max 4 (D + betti*q + bad*D + boundary + 2) ≤ n/2)
    (weil : q^n + 1 ≤ points + betti*q^(n/2+1) + boundary) :
    ((n/2+1)*q^(n/2) + bad)*D < points := by
  apply threshold_of_weil_lower hq large
  have h : q^(2*(n/2)) ≤ q^n := Nat.pow_le_pow_right (by omega) (by omega)
  have errorTerm : betti * q^(n/2+1) = (betti*q) * q^(n/2) := by
    rw [pow_succ]
    ac_rfl
  rw [errorTerm] at weil
  exact (Nat.add_le_add_right h 1).trans weil

/-- The usual real-valued Hasse–Weil estimate implies the integral
lower bound used for prime extraction, after removing a bounded
number of points at infinity. -/
theorem affine_lower_of_hasse_weil {q n betti count points boundary : ℕ} (hq : 1 ≤ q)
    (hw : |(count : ℝ) - ((q : ℝ)^n + 1)| ≤
      (betti : ℝ) * (q : ℝ)^((n : ℝ) / 2))
    (affine : count ≤ points + boundary) :
    q^n + 1 ≤ points + betti*q^(n/2+1) + boundary := by
  have exponent : (n : ℝ)/2 ≤ ((n/2+1 : ℕ) : ℝ) := by
    have h : n ≤ 2*(n/2+1) := by omega
    have h' : (n : ℝ) ≤ 2*((n/2+1 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have size : (q : ℝ)^((n : ℝ) / 2) ≤ (q : ℝ)^(n/2+1 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) exponent
  have geom := (neg_le_abs ((count : ℝ) - ((q : ℝ)^n + 1))).trans hw
  have geom' := geom.trans (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg _))
  have count_le : (count : ℝ) ≤ (points : ℝ) + (boundary : ℝ) := by exact_mod_cast affine
  exact_mod_cast (show (q : ℝ)^n + 1 ≤
    (points : ℝ) + (betti : ℝ)*(q : ℝ)^(n/2+1 : ℕ) + (boundary : ℝ) by linarith)

end
end Fpt.Rosen
