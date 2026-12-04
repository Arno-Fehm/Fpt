import Fpt.Section03.CharThree.GeometricPoints
import Fpt.Section03.General.EllipticGalois
import Mathlib.Tactic.ComputeDegree

/-! Geometric divisibility by two for an arbitrary smooth Weierstrass
equation over a separably closed field of characteristic three. Mathlib's
duplication formula has a quartic numerator and a cubic denominator with
no simultaneous zero on the nonsingular curve. Both the equation for the
abscissa of a half and the equation recovering its ordinate have degree
prime to the characteristic. -/
namespace Fpt.MilneGoodReduction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
variable {K : Type*} [Field K] [CharP K 3] [IsSepClosed K] (W : WeierstrassCurve K)

private theorem half_abscissa (x : K) :
    ∃ u : K, u ^ 4 - W.b₄ * u ^ 2 - 2 * W.b₆ * u - W.b₈ =
      x * (4 * u ^ 3 + W.b₂ * u ^ 2 + 2 * W.b₄ * u + W.b₆) := by
  let f : K[X] := X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈ -
    C x * (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆)
  have hd : f.natDegree = 4 := by dsimp [f]; compute_degree!
  obtain ⟨u, hu⟩ := Fpt.CharThree.exists_root_of_char_not_dvd 3 f (by rw [hd]; decide)
  exact ⟨u, sub_eq_zero.mp (by simpa [f, IsRoot.def] using hu)⟩

private theorem ordinate (u : K) : ∃ v, W.toAffine.Equation u v := by
  let f : K[X] := X^2 + C (W.a₁*u + W.a₃)*X - C (u^3 + W.a₂*u^2 + W.a₄*u + W.a₆)
  have hd : f.natDegree = 2 := by dsimp [f]; compute_degree!
  obtain ⟨v, hv⟩ := Fpt.CharThree.exists_root_of_char_not_dvd 3 f (by rw [hd]; decide)
  refine ⟨v, (W.toAffine.equation_iff u v).mpr ?_⟩
  have he : v^2 + (W.a₁*u + W.a₃)*v - (u^3 + W.a₂*u^2 + W.a₄*u + W.a₆) = 0 := by
    simpa [f, IsRoot.def] using hv
  linear_combination he

/-- Every geometric point has a half, including for ordinary elliptic curves
and over imperfect separably closed fields. -/
theorem doubling_surjective [W.IsElliptic] [DecidableEq K] :
    Function.Surjective (nsmulAddMonoidHom (α := W.toAffine.Point) 2) := by
  rintro (_ | ⟨x, y, hxy⟩)
  · exact ⟨0, (nsmulAddMonoidHom (α := W.toAffine.Point) 2).map_zero⟩
  obtain ⟨u, hu⟩ := half_abscissa W x
  obtain ⟨v, hv⟩ := ordinate W u
  have hns := W.toAffine.equation_iff_nonsingular.mp hv
  have hd : 4 * u ^ 3 + W.b₂ * u ^ 2 + 2 * W.b₄ * u + W.b₆ ≠ 0 := by
    intro h
    rcases den_duplication_ne_zero_or_num_duplication_ne_zero hns with hn | hn
    · exact hn h
    · exact hn (hu.trans (by rw [h, mul_zero]))
  have hy : v ≠ W.toAffine.negY u v := (den_duplication_eq_zero_iff hv).not.mp hd
  have hx : W.toAffine.addX u u (W.toAffine.slope u u v v) = x := by
    rw [addX_self_of_Y_ne hv hy]
    exact (div_eq_iff hd).mpr hu
  let Q : W.toAffine.Point := .some u v hns
  have hsum : Q + Q = .some _ _ (nonsingular_add hns hns (fun e => hy e.2)) := Point.add_of_Y_ne hy
  rcases (Point.X_eq_iff (h₁ := nonsingular_add hns hns (fun e => hy e.2)) (h₂ := hxy)).mp hx with h | h
  · exact ⟨Q, (two_nsmul Q).trans (hsum.trans h)⟩
  · refine ⟨-Q, ?_⟩
    change 2 • (-Q) = _
    rw [smul_neg, two_nsmul, hsum, h, neg_neg]

omit [IsSepClosed K] in
/-- The form of geometric divisibility used in the Kummer map over a
characteristic-three local field. -/
theorem geometric_doubling [W.IsElliptic] [DecidableEq (SeparableClosure K)] :
    Function.Surjective (nsmulAddMonoidHom (α := Fpt.EllipticGalois.Points W (SeparableClosure K)) 2) :=
  doubling_surjective (W.map (algebraMap K (SeparableClosure K)))

end
end Fpt.MilneGoodReduction
