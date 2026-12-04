import Fpt.References.PoonenStoll.ExceptionalPoints
import Mathlib.Algebra.Polynomial.BigOperators

/-! A uniform bound for the points excluded by finitely many numerators
and denominators on the affine chart of a short Weierstrass curve. -/
namespace Fpt.PoonenStoll
open Fpt.CharThree Polynomial WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
variable {k ι : Type} [Field k] (a b : k) (s : Finset ι) (A B : ι → k[X])

def chartExceptions : Finset (shortModel a b).toAffine.Point :=
  exceptionalPoints a b (∏ i ∈ s, chartNorm a b (A i) (B i))

theorem chartExceptions_card :
    (chartExceptions a b s A B).card ≤
      2 * (∑ i ∈ s, max (2 * (A i).natDegree) (3 + 2 * (B i).natDegree)) + 1 := by
  apply (exceptionalPoints_card ..).trans
  apply Nat.add_le_add_right _ 1
  apply Nat.mul_le_mul_left 2
  exact (natDegree_prod_le s _).trans (Finset.sum_le_sum fun i _ => chartNorm_degree_le a b (A i) (B i))

/-- Every point outside the exceptional set is affine and all prescribed
chart functions take a nonzero value there, simultaneously. -/
theorem exists_coordinates_of_notMem_chartExceptions
    (nonzero : ∀ i ∈ s, A i ≠ 0 ∨ B i ≠ 0) {P : (shortModel a b).toAffine.Point}
    (outside : P ∉ chartExceptions a b s A B) :
    ∃ (x y : k) (h : (shortModel a b).toAffine.Nonsingular x y), P = .some x y h ∧
      ∀ i ∈ s, (A i).eval x + y * (B i).eval x ≠ 0 := by
  cases P with
  | zero => exact (outside (Finset.mem_insert_self ..)).elim
  | some x y h =>
    refine ⟨x, y, h, rfl, ?_⟩
    intro i hi hv
    apply outside
    apply affine_point_mem_exceptional a b (Finset.prod_ne_zero_iff.mpr fun j hj =>
      chartNorm_ne_zero a b (nonzero j hj)) h
    rw [eval_prod]
    apply Finset.prod_eq_zero hi
    have eq : y ^ 2 = x ^ 3 - a * x + b := by
      simpa [equation_iff, shortModel, sub_eq_add_neg] using h.1
    exact chartNorm_root a b eq hv

end
end Fpt.PoonenStoll
