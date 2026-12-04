import Fpt.References.MilneGoodReduction.FiniteTwoTorsion
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Logic.Equiv.Option

/-! The three nonidentity geometric two-torsion points of a smooth Weierstrass
curve in odd characteristic, in arbitrary Weierstrass coordinates. -/

namespace Fpt.MilneLocalEuler
noncomputable section
open Fpt.Kummer WeierstrassCurve.Affine Polynomial

/-- The permutation set of nonzero elements of an additive module. -/
abbrev NonzeroPoints (V : Type*) [Zero V] := {v : V // v ≠ 0}

section Roots
variable {L : Type*} [Field L] [dec : DecidableEq L] [NeZero (2 : L)]
  (W : WeierstrassCurve.Affine L) [W.IsElliptic]

private theorem leading_ne : W.twoTorsionPolynomial.a ≠ 0 := by
  change (4 : L) ≠ 0
  rw [show (4 : L) = 2 * 2 by norm_num1]
  exact mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)

/-- The abscissa of a nonzero two-torsion point is a root of the division cubic. -/
private def torsionRoot : NonzeroPoints (torsionTwo W.Point) →
    {x : L // W.twoTorsionPolynomial.toPoly.IsRoot x}
  | ⟨⟨.zero, _⟩, hn⟩ => False.elim (hn (Subtype.ext rfl))
  | ⟨⟨.some x y h, ht⟩, _⟩ => ⟨x, Point.isRoot_twoTorsionPolynomial_of_add_self h (by
      change 2 • Point.some x y h = 0 at ht
      simpa only [two_nsmul] using ht)⟩

/-- An abscissa determines exactly one nonidentity point of order two. -/
def nonzeroTwoEquivRoots : NonzeroPoints (torsionTwo W.Point) ≃
    {x : L // W.twoTorsionPolynomial.toPoly.IsRoot x} := by
  apply Equiv.ofBijective (torsionRoot W)
  constructor
  · rintro ⟨⟨P,hP⟩,nP⟩ ⟨⟨Q,hQ⟩,nQ⟩ he
    apply Subtype.ext
    apply Subtype.ext
    cases P with
    | zero => exact False.elim (nP (Subtype.ext rfl))
    | some x y h =>
      cases Q with
      | zero => exact False.elim (nQ (Subtype.ext rfl))
      | some x' y' h' =>
        have hx : x = x' := congrArg Subtype.val he
        have hself : Point.some x' y' h' = -Point.some x' y' h' := by
          apply eq_neg_of_add_eq_zero_left
          change 2 • Point.some x' y' h' = 0 at hQ
          simpa only [two_nsmul] using hQ
        exact (Point.X_eq_iff (h₁ := h) (h₂ := h')).mp hx |>.elim id (·.trans hself.symm)
  · rintro ⟨x,hx⟩
    obtain ⟨y,h,ht⟩ := (Point.isRoot_twoTorsionPolynomial_iff inferInstance W.isUnit_Δ.ne_zero x).mp hx
    refine ⟨⟨⟨.some x y h, ?_⟩, ?_⟩, rfl⟩
    · change 2 • Point.some x y h = 0
      simpa only [two_nsmul] using ht
    · intro he
      exact Point.some_ne_zero h (congrArg Subtype.val he)

theorem twoTorsionPolynomial_separable : W.twoTorsionPolynomial.toPoly.Separable := by
  let f := W.twoTorsionPolynomial.toPoly
  have hs := SplittingField.splits f
  apply (nodup_aroots_iff_of_splits (Cubic.ne_zero_of_a_ne_zero (leading_ne W)) hs).mp
  have hn := (Cubic.discr_ne_zero_iff_roots_nodup (leading_ne W) hs).mp
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr (NeZero.ne 2)))
  simpa only [Cubic.map_roots, aroots_def] using hn

/-- Over a separably closed field of odd characteristic the three roots of
the separable division cubic give all nonidentity two-torsion points. -/
theorem card_nonzero_twoTorsion [IsSepClosed L] :
    Nat.card (NonzeroPoints (torsionTwo W.Point)) = 3 := by
  let f := W.twoTorsionPolynomial.toPoly
  have hf : f ≠ 0 := Cubic.ne_zero_of_a_ne_zero (leading_ne W)
  let e : f.rootSet L ≃ {x : L // f.IsRoot x} := Equiv.subtypeEquivRight
    (fun x => by rw [mem_rootSet, and_iff_right hf]; simp [IsRoot.def])
  rw [Nat.card_congr (nonzeroTwoEquivRoots W), ← Nat.card_congr e, Nat.card_eq_fintype_card]
  exact (card_rootSet_eq_natDegree (twoTorsionPolynomial_separable W)
    (IsSepClosed.splits_codomain f (twoTorsionPolynomial_separable W))).trans
      (Cubic.natDegree_of_a_ne_zero (leading_ne W))

/-- The full geometric kernel of doubling has four elements. -/
theorem card_twoTorsion [IsSepClosed L] : Nat.card (torsionTwo W.Point) = 4 := by
  obtain rfl : dec = Classical.decEq L := Subsingleton.elim _ _
  letI : DecidableEq L := Classical.decEq L
  let : Finite (torsionTwo W.Point) := MilneGoodReduction.finite_two_torsion W
  rw [← Nat.card_congr (Equiv.optionSubtypeNe (0 : torsionTwo W.Point)), Finite.card_option]
  exact congrArg (· + 1) (card_nonzero_twoTorsion W)

end Roots
end
end Fpt.MilneLocalEuler
