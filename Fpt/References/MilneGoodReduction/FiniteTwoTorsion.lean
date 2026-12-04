import Fpt.Section03.General.EllipticGalois
import Fpt.Section03.General.TorsionCohomology

/-! Over a field of characteristic different from two, an affine point
killed by two is determined by its x-coordinate, a root of the two-torsion
cubic. This also applies over an infinite separably closed field. -/

namespace Fpt.MilneGoodReduction
noncomputable section
open Fpt.Kummer WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {L : Type*} [Field L] [NeZero (2 : L)] (W : WeierstrassCurve.Affine L)

private theorem cubic_ne_zero : W.twoTorsionPolynomial.toPoly ≠ 0 := by
  intro h
  have h4 : (4 : L) = 0 := congrArg Cubic.a ((Cubic.toPoly_eq_zero_iff _).mp h)
  have h2 := NeZero.ne (2 : L)
  exact (mul_ne_zero h2 h2) ((by norm_num : (2:L)*2=4).trans h4)

private def torsionLabel : torsionTwo W.Point → Option {x : L // x ∈ W.twoTorsionPolynomial.toPoly.roots} :=
  fun ⟨P,hP⟩ => match P, hP with
  | .zero, _ => none
  | .some x y h, ht => some ⟨x, (Polynomial.mem_roots (cubic_ne_zero W)).mpr
      (Point.isRoot_twoTorsionPolynomial_of_add_self h (by
        change 2 • Point.some x y h = 0 at ht
        simpa only [two_nsmul] using ht))⟩

/-- Finiteness of two-torsion on any Weierstrass curve in odd characteristic. -/
theorem finite_two_torsion : Finite (torsionTwo W.Point) := by
  apply Finite.of_injective (torsionLabel W)
  rintro ⟨P,hP⟩ ⟨Q,hQ⟩ he
  apply Subtype.ext
  cases P with
  | zero => cases Q <;> first | rfl | contradiction
  | some x y h =>
    cases Q with
    | zero => contradiction
    | some x' y' h' =>
      have ex : x = x' := congrArg Subtype.val (Option.some.inj he)
      subst x'
      have h₂ : Point.some x y' h' + Point.some x y' h' = 0 := by
        change 2 • Point.some x y' h' = 0 at hQ
        simpa only [two_nsmul] using hQ
      have hy : y' = W.negY x y' := by
        by_contra hn
        rw [Point.add_self_of_Y_ne hn] at h₂
        exact Point.some_ne_zero _ h₂
      apply (Point.some.injEq ..).mpr
      refine ⟨rfl, ?_⟩
      exact (Y_eq_of_X_eq h.1 h'.1 rfl).elim id (fun e => e.trans hy.symm)

end
end Fpt.MilneGoodReduction
