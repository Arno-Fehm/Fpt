import WeilConjectures.AlgebraicGeometry.Cohomology.ProjectiveSpaceTwist

/-! An effective size bound for the space of norms of homogeneous sections. -/

namespace Fpt.MilneConstant

open AlgebraicGeometry ProjectiveSpace

universe u

/-- In degree `b`, a monomial has each exponent between zero and `b`. This
gives a coordinate count sufficient for uniform projective boundedness. -/
theorem finrankH_twist_le_power (k : Type u) [Field k] (d b : ℕ) :
    (twist (ULift.{u} (Fin (d + 1))) (Spec (.of k)) b).finrankH k 0 ≤ (b + 1) ^ (d + 1) := by
  let n : Type u := ULift.{u} (Fin (d + 1))
  obtain ⟨e⟩ := nonempty_H_zero_twist_linearEquiv (n := n) k b
  refine e.finrank_eq.le.trans ?_
  rw [Module.finrank_eq_nat_card_basis (homogeneousSubmoduleBasis n k b)]
  let f (s : {s : n →₀ ℕ // s.degree = b}) (i : n) : Fin (b + 1) :=
    ⟨s.1 i, Nat.lt_succ_of_le ((Finsupp.le_degree i s.1).trans_eq s.2)⟩
  have hf : Function.Injective f := by
    intro a c h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by simp [Nat.card_eq_fintype_card, n])

end Fpt.MilneConstant
