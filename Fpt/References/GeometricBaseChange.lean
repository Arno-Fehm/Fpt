import Fpt.References.ProjectiveLineLocal
import Fpt.Section01.FiniteDescent
import Mathlib.FieldTheory.Perfect

/-! Normalized orders at a geometric point agree with those at its closed
point over a perfect constant field. This is unramified constant extension
on the affine line. -/
namespace Fpt
open Polynomial
noncomputable section
variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]

omit [Algebra.IsAlgebraic k L] in
theorem geometric_coeff_map_eval (t : L) (f : Polynomial k) :
    aeval t (f.map (algebraMap k L)) = aeval t f := by rw [aeval_def,aeval_def,eval₂_map]; simp

theorem geometricPlace_map_polynomial [PerfectField k] (t : L) (f : Polynomial k) :
    (geometricPlace (k := L) t).val (algebraMap L[X] (RatFunc L) (f.map (algebraMap k L))) =
    (geometricPlace (k := k) t).val (algebraMap k[X] (RatFunc k) f) := by
  let i := algebraMap k L
  let M := minpoly k t
  have hM : M ≠ 0 := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  have heM : aeval t M = 0 := minpoly.aeval _ _
  have hdM : aeval t M.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k t).aeval_derivative_ne_zero heM
  have h₀ : (geometricPlace (k := k) t).val (algebraMap k[X] (RatFunc k) M) = WithZero.exp (-1 : ℤ) :=
    geometricPlace_simple t heM hdM
  have h₁ : (geometricPlace (k := L) t).val (algebraMap L[X] (RatFunc L) (M.map i)) =
      WithZero.exp (-1 : ℤ) := by
    apply geometricPlace_simple t
    · rw [geometric_coeff_map_eval,heM]
    · rw [derivative_map,geometric_coeff_map_eval]
      exact hdM
  by_cases hf : f = 0
  · simp [hf]
  by_cases hr : aeval t f = 0
  · obtain ⟨a,ha⟩ := minpoly.dvd k t hr
    have ha' : f = M*a := ha
    have ha₀ : a ≠ 0 := fun hz => hf (by simp [ha',hz])
    have hd : a.natDegree < f.natDegree := by
      rw [ha',natDegree_mul hM ha₀]
      have hpos : 0 < M.natDegree := minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
      omega
    have ih := geometricPlace_map_polynomial t a
    rw [ha',Polynomial.map_mul,map_mul,map_mul,map_mul,map_mul,h₁,h₀,ih]
  · rw [geometricPlace_unit t hr,geometricPlace_unit t (by rwa [geometric_coeff_map_eval])]
termination_by f.natDegree

theorem geometricPlace_lift [PerfectField k] (t : L) (x : RatFunc k) :
    (geometricPlace (k := L) t).val (liftConstants (algebraMap k L) x) =
    (geometricPlace (k := k) t).val x := by
  conv => lhs; rw [← x.num_div_denom]
  rw [map_div₀,liftConstants_poly,liftConstants_poly,map_div₀,geometricPlace_map_polynomial,
    geometricPlace_map_polynomial,← map_div₀,RatFunc.num_div_denom]

variable (t : L)

theorem geometric_regular_eval {v : RatFunc L} (hv : (geometricPlace (k := L) t).Regular v) (f : L[X]) :
    (geometricPlace (k := L) t).Regular (aeval v f) := by
  let P : Place L := geometricPlace t
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact P.val.map_add_le hf hg
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    change P.val (RatFunc.C c * v ^ n) ≤ 1
    rw [map_mul,map_pow]
    have hc : P.val (RatFunc.C c) ≤ 1 := by
      rw [← RatFunc.algebraMap_C,geometricPlace_algebraMap]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
    exact (mul_le_mul' hc (pow_le_one₀ zero_le hv)).trans (by simp)

theorem geometric_value_at_residue {v : RatFunc L} {y : L}
    (hv : (geometricPlace (k := L) t).Regular v)
    (hz : (geometricPlace (k := L) t).val (v-RatFunc.C y) < 1)
    (H : L[X]) (hH : H.eval y ≠ 0) :
    (geometricPlace (k := L) t).val (aeval v H) = 1 := by
  let P : Place L := geometricPlace t
  obtain ⟨f,hf⟩ := X_sub_C_dvd_sub_C_eval (p := H) (a := y)
  have he := congrArg (aeval v) hf
  simp only [map_sub,aeval_C,aeval_X,map_mul] at he
  have hconst : P.val (RatFunc.C (H.eval y)) = 1 := by
    rw [← RatFunc.algebraMap_C]
    apply geometricPlace_unit t
    simpa using hH
  change P.val ((algebraMap L (RatFunc L)) (H.eval y)) = 1 at hconst
  rw [sub_eq_iff_eq_add.mp he,P.val.map_add_eq_of_lt_right,hconst]
  rw [map_mul,hconst]
  exact (mul_le_of_le_one_right' (geometric_regular_eval t hv f)).trans_lt hz

end
end Fpt
