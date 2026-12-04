import Fpt.Section03.CharThree.ArithmeticCohomology
import Fpt.Section03.CharThree.QuarticDescent

/-! The root covering as an actual Selmer class. The equivalence between
Kummer membership and a nonzero rational affine witness uses the
infinitude of the rational elliptic group in its forward direction. -/
namespace Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
open Polynomial Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace

variable {F : Type} [Field F] [CharP F 3]

/-- A square root for the twist and a separable branch root always exist. -/
theorem exists_branch_data {a t : F} (ha : a≠0) :
    ∃ (τ : SeparableClosure F), τ^2=algebraMap F (SeparableClosure F) t ∧
      Nonempty (BranchRoots (algebraMap F (SeparableClosure F) a)) := by
  let S := SeparableClosure F
  let a' := algebraMap F S a
  have ha' : a'≠0 := (_root_.map_ne_zero _).2 ha
  let : NeZero (2:S) := ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩
  obtain ⟨τ,hτ⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F S t) 2
  have hd : 0<(reciprocalPolynomial a').natDegree := by rw [reciprocal_natDegree]; decide
  obtain ⟨r,hr⟩ := IsSepClosed.exists_root (reciprocalPolynomial a') (natDegree_pos_iff_degree_pos.mp hd).ne' (reciprocal_separable ha')
  exact ⟨τ,hτ,⟨⟨r,hr⟩⟩⟩

/-- The absolute root class of the given quartic. The branch and trivializing
square root entering its construction have no effect on this class. -/
def absoluteBranchClass {a t : F} (ha : a≠0) (ht : t≠0) :
    HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a))) :=
  let d := exists_branch_data (t:=t) ha
  branchClass ha ht d.choose_spec.1 d.choose_spec.2.some

theorem absoluteBranchClass_eq {a t : F} (ha : a≠0) (ht : t≠0) {τ : SeparableClosure F}
    (hτ : τ^2=algebraMap F (SeparableClosure F) t) (r : BranchRoots (algebraMap F (SeparableClosure F) a)) :
    absoluteBranchClass ha ht=branchClass ha ht hτ r :=
  branchClass_independent ha ht _ _ _ _

/-- Irreducibility of the reciprocal quartic forces the absolute two-torsion
class to be nonzero. -/
theorem absoluteBranchClass_ne_zero {a t : F} (ha : a≠0) (ht : t≠0) (hi : Irreducible (reciprocalPolynomial a)) :
    absoluteBranchClass ha ht≠0 := by
  obtain ⟨τ,hτ,⟨r⟩⟩ := exists_branch_data (t:=t) ha
  rw [absoluteBranchClass_eq ha ht hτ r]
  have ha' := (_root_.map_ne_zero (algebraMap F (SeparableClosure F))).2 ha
  apply branchClass_ne_zero_of_no_root ha ht hτ (IsSepClosed.splits_of_separable _ (reciprocal_separable ha'))
    (IsSepClosed.splits_of_separable _ (cubicResolvent_separable ha'))
  rintro ⟨x,hx⟩
  have h := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi hx)
  rw [reciprocal_natDegree] at h
  contradiction

/-- On a curve with infinitely many rational points, membership in the
actual Kummer image is equivalent to a rational original-chart witness
with both coordinates nonzero. -/
theorem absoluteBranchClass_mem_kummer_iff {a t : F} (ha : a≠0) (ht : t≠0) [Infinite (Geometric a t F)] :
    absoluteBranchClass ha ht ∈
      (delta (geometricCoboundary (shortModel (t^2*a) (t^3*a))) (geometric_doubling _ _ (mul_ne_zero (pow_ne_zero _ ht) ha))).range ↔
      ∃ x y : F, x≠0 ∧ y≠0 ∧ y^2=t*(a*x^4+x+1) := by
  obtain ⟨τ,hτ,⟨r⟩⟩ := exists_branch_data (t:=t) ha
  rw [absoluteBranchClass_eq ha ht hτ r,delta_range]
  constructor
  · exact exists_quartic_nonzero_of_forget_eq_zero ha ht hτ r
  · rintro ⟨_,_,_,_,he⟩
    exact branchClass_forget_eq_zero_of_original ha ht hτ r he

end
end Fpt.CharThree
