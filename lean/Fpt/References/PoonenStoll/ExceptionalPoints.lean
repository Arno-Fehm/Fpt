import Fpt.Section03.CharThree.ShortModelMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Bounded exceptional sets on the affine chart of a short Weierstrass
curve. The x-coordinate of a zero of a function A(x)+yB(x) is a zero
of its norm polynomial. The two sheets and the origin are counted. -/
namespace Fpt.PoonenStoll
open Fpt.CharThree Polynomial WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k]
variable (a b : k)
private def pointOrOrigin (x y : k) : (shortModel a b).toAffine.Point := by
  classical
  exact if h : (shortModel a b).toAffine.Nonsingular x y then .some x y h else .zero

/-- The origin and all geometric points above the roots of p. -/
def exceptionalPoints (p : k[X]) : Finset (shortModel a b).toAffine.Point :=
  insert .zero (p.roots.toFinset.biUnion fun x =>
    ((X^2-C (x^3-a*x+b)).roots.toFinset.image (pointOrOrigin a b x)))

theorem exceptionalPoints_card (p : k[X]) :
    (exceptionalPoints a b p).card ≤ 2*p.natDegree+1 := by
  have size (x : k) : (((X^2-C (x^3-a*x+b)).roots.toFinset).image (pointOrOrigin a b x)).card ≤ 2 :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans_eq natDegree_X_pow_sub_C))
  apply (Finset.card_insert_le ..).trans
  apply Nat.add_le_add_right _ 1
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _x ∈ p.roots.toFinset, 2 := Finset.sum_le_sum (fun x _ => size x)
    _ = 2*p.roots.toFinset.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 ((Multiset.toFinset_card_le _).trans (card_roots' p))

theorem affine_point_mem_exceptional {p : k[X]} (hp : p ≠ 0) {x y : k}
    (h : (shortModel a b).toAffine.Nonsingular x y) (root : p.eval x = 0) :
    Point.some x y h ∈ exceptionalPoints a b p := by
  have hy : y^2=x^3-a*x+b := by
    simpa [equation_iff,shortModel,sub_eq_add_neg] using h.1
  have nz : (X^2-C (x^3-a*x+b) : k[X]) ≠ 0 := by
    intro eq
    have deg := congrArg natDegree eq
    rw [natDegree_X_pow_sub_C,natDegree_zero] at deg
    omega
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr root),Finset.mem_image.mpr ⟨y,?_,?_⟩⟩
  · apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).mpr
    simp [IsRoot,hy]
  · simp [pointOrOrigin,h]

def chartNorm (A B : k[X]) : k[X] := A^2 - (X^3-C a*X+C b)*B^2

private theorem short_cubic_degree : (X^3-C a*X+C b : k[X]).natDegree = 3 := by
  have lt : (C a * X : k[X]).natDegree < (X^3 : k[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le a X).trans_lt (by simp)
  have top : (X^3-C a*X : k[X]).natDegree = 3 := (natDegree_sub_eq_left_of_natDegree_lt lt).trans (natDegree_X_pow 3)
  exact (natDegree_add_eq_left_of_natDegree_lt (by rw [top,natDegree_C]; decide)).trans top

theorem chartNorm_ne_zero {A B : k[X]} (nonzero : A ≠ 0 ∨ B ≠ 0) : chartNorm a b A B ≠ 0 := by
  let g : k[X] := X^3-C a*X+C b
  have hd : g.natDegree = 3 := short_cubic_degree a b
  have hg : g ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  by_cases hb : B = 0
  · have ha := nonzero.resolve_right (not_not.mpr hb)
    simpa [chartNorm,hb] using pow_ne_zero 2 ha
  · intro h
    have eq : A^2 = g*B^2 := sub_eq_zero.mp h
    have deg := congrArg natDegree eq
    rw [natDegree_pow,natDegree_mul hg (pow_ne_zero 2 hb),natDegree_pow,hd] at deg
    omega

theorem chartNorm_degree_le (A B : k[X]) :
    (chartNorm a b A B).natDegree ≤ max (2*A.natDegree) (3+2*B.natDegree) := by
  apply (natDegree_sub_le _ _).trans
  apply max_le_max
  · exact (natDegree_pow ..).le
  · exact natDegree_mul_le.trans
      (Nat.add_le_add (short_cubic_degree a b).le (natDegree_pow ..).le)

theorem chartNorm_root {A B : k[X]} {x y : k} (h : y^2=x^3-a*x+b)
    (vanish : A.eval x+y*B.eval x=0) : (chartNorm a b A B).eval x=0 := by
  simp only [chartNorm,eval_sub,eval_pow,eval_mul,eval_add,eval_X,eval_C,← h]
  linear_combination (A.eval x-y*B.eval x)*vanish

end
end Fpt.PoonenStoll
