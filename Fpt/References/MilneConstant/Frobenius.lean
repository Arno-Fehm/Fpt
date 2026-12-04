import Fpt.Section03.CharThree.Isotrivial
import Fpt.Section03.General.ReductionBaseChange

/-! Frobenius on the constant elliptic curve `y² = x³ - x` in characteristic three. -/
namespace Fpt.MilneConstant
noncomputable section
open Fpt.CharThree Fpt.EllipticReduction WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3]
private abbrev curve (k : Type) [Field k] := (constantModel k).toAffine

private theorem frobenius_model_map :
    (constantModel K).map (frobenius K 3) = constantModel K := by
  simp [constantModel, shortModel_map]

/-- Arithmetic 3-power Frobenius, on points over any characteristic-three field. -/
def constantFrobenius : AddMonoid.End (constantModel K).toAffine.Point :=
  (pointCongr frobenius_model_map).toAddMonoidHom.comp
    (pointMap (frobenius K 3) (constantModel K))

theorem constantFrobenius_some {x y : K} (h : (constantModel K).toAffine.Nonsingular x y) :
    ∃ h', constantFrobenius (.some x y h) = .some (x ^ 3) (y ^ 3) h' := by
  obtain ⟨H, e⟩ := pointMap_some (frobenius K 3) (constantModel K) h
  change ∃ h', pointCongr frobenius_model_map (pointMap (frobenius K 3) (constantModel K)
    (.some x y h)) = .some (x ^ 3) (y ^ 3) h'
  rw [e, pointCongr_some]
  have h' : (curve K).Nonsingular (x ^ 3) (y ^ 3) := by
    rw [frobenius_model_map] at H
    exact H
  exact ⟨h', rfl⟩

omit [CharP K 3] in
private theorem constant_negY (x y : K) : (curve K).negY x y = -y := by
  simp [negY, constantModel, shortModel]

omit [CharP K 3] in
private theorem constant_addX (x z m : K) : (curve K).addX x z m = m ^ 2 - x - z := by
  simp [addX, constantModel, shortModel]

omit [CharP K 3] in
private theorem constant_addY (x z y m : K) :
    (curve K).addY x z y m = -(m * ((curve K).addX x z m - x) + y) := by
  rw [addY, constant_negY, negAddY]

private theorem three_smul_affine {x y : K} (h : (curve K).Nonsingular x y)
    {h₉ : (curve K).Nonsingular (x ^ 9) (y ^ 9)} :
    (3 : ℕ) • Point.some x y h = -Point.some (x ^ 9) (y ^ 9) h₉ := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have eqn : y ^ 2 = x ^ 3 - x := by
    simpa [constantModel, shortModel, sub_eq_add_neg] using ((curve K).equation_iff x y).mp h.1
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  by_cases hy : y = 0
  · subst y
    have hx : x ^ 3 = x := sub_eq_zero.mp (by simpa using eqn.symm)
    have hx₉ : x ^ 9 = x := calc
      x ^ 9 = (x ^ 3) ^ 3 := by ring
      _ = x := by rw [hx, hx]
    have hzero : (0 : K) = (curve K).negY x 0 := by rw [constant_negY, neg_zero]
    rw [Point.add_self_of_Y_eq hzero, zero_add, Point.neg_some,
      Point.some.injEq, constant_negY]
    simp [hx₉]
  have hny : y ≠ (curve K).negY x y := by
    rw [constant_negY]
    intro he
    apply hy
    linear_combination -(y * h3) + (he + he)
  let d := y⁻¹
  have tangent : (curve K).slope x x y y = d := by
    rw [slope_of_Y_ne rfl hny, constant_negY]
    rw [show y - -y = -y by linear_combination y * h3]
    simp only [constantModel, shortModel, h3, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    simp [d]
  have dx : (curve K).addX x x ((curve K).slope x x y y) = x + d ^ 2 := by
    rw [tangent, constant_addX]
    linear_combination -x * h3
  have dy : (curve K).addY x x y ((curve K).slope x x y y) = -y - d ^ 3 := by
    rw [constant_addY, dx, tangent]
    ring
  have hx₂ : (curve K).addX x x ((curve K).slope x x y y) ≠ x := by
    rw [dx]
    simpa [d] using hy
  have secant : (curve K).slope ((curve K).addX x x ((curve K).slope x x y y)) x
      ((curve K).addY x x y ((curve K).slope x x y y)) y = y ^ 3 - d := by
    rw [slope_of_X_ne hx₂, dx, dy]
    dsimp [d]
    field_simp [hy]
    linear_combination -y ^ 4 * h3
  have x₉ : x ^ 9 = y ^ 6 + y ^ 2 + x := by
    calc
      x ^ 9 = (x ^ 3 - x) ^ 3 + (x ^ 3 - x) + x := by
        linear_combination (x ^ 7 - x ^ 5) * h3
      _ = _ := by rw [← eqn]; ring
  have tx : (curve K).addX ((curve K).addX x x ((curve K).slope x x y y)) x
      ((curve K).slope ((curve K).addX x x ((curve K).slope x x y y)) x ((curve K).addY x x y ((curve K).slope x x y y)) y)
      = x ^ 9 := by
    rw [secant, dx, constant_addX, x₉]
    dsimp [d]
    field_simp [hy]
    linear_combination -(x * y ^ 2 + y ^ 4) * h3
  rw [Point.add_self_of_Y_ne hny, Point.add_of_X_ne hx₂, Point.neg_some,
    Point.some.injEq, constant_negY]
  refine ⟨tx, ?_⟩
  rw [constant_addY, tx, secant, dx, dy, x₉]
  dsimp [d]
  field_simp [hy]
  linear_combination y ^ 4 * h3

/-- Frobenius squared equals multiplication by −3 on every geometric point. -/
theorem constantFrobenius_sq (P : (constantModel K).toAffine.Point) :
    constantFrobenius (constantFrobenius P) = (-3 : ℤ) • P := by
  cases P with
  | zero => change constantFrobenius (constantFrobenius 0) = (-3 : ℤ) • 0; simp
  | some x y h =>
    obtain ⟨h₃, e₃⟩ := constantFrobenius_some h
    obtain ⟨h₉, e₉⟩ := constantFrobenius_some h₃
    rw [e₃, e₉, neg_smul]
    change _ = -((3 : ℕ) • Point.some x y h)
    have hx : (x ^ 3) ^ 3 = x ^ 9 := by ring
    have hy : (y ^ 3) ^ 3 = y ^ 9 := by ring
    generalize (x ^ 3) ^ 3 = X at h₉ hx ⊢
    generalize (y ^ 3) ^ 3 = Y at h₉ hy ⊢
    subst X Y
    rw [three_smul_affine h (h₉ := h₉), neg_neg]

/-- The square of the `3^h`-power Frobenius acts by the integer `(-3)^h`. -/
theorem constantFrobenius_even (h : ℕ) (P : (constantModel K).toAffine.Point) :
    (constantFrobenius (K := K) ^ (2 * h)) P = (-3 : ℤ) ^ h • P := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, pow_add, pow_two]
    simp only [AddMonoid.End.coe_mul, Function.comp_apply]
    rw [constantFrobenius_sq, map_zsmul, ih, pow_succ', mul_smul]

end
end Fpt.MilneConstant
