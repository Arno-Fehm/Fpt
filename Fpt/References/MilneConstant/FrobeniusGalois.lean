import Fpt.References.MilneConstant.FrobeniusFactor
import Mathlib.FieldTheory.Finite.GaloisField

/-! The finite-field Galois action on the constant elliptic curve and its Tate module. -/
namespace Fpt.MilneConstant
noncomputable section
open Fpt.CharThree Fpt.EllipticReduction WeierstrassCurve.Affine AddCommGroup
attribute [local instance] Classical.decEq

variable {K : Type} [Field K]

private theorem coefficient_map (σ : K →+* K) : (constantModel K).map σ = constantModel K := by
  simp [constantModel, shortModel_map]

/-- The Galois action on the constant Weierstrass equation, by acting on coordinates. -/
def constantCoefficientAction (σ : K →+* K) : AddMonoid.End (constantModel K).toAffine.Point :=
  (pointCongr (coefficient_map σ)).toAddMonoidHom.comp (pointMap σ (constantModel K))

theorem constantCoefficientAction_some (σ : K →+* K) {x y : K}
    (h : (constantModel K).toAffine.Nonsingular x y) :
    ∃ h', constantCoefficientAction σ (.some x y h) = .some (σ x) (σ y) h' := by
  obtain ⟨H, e⟩ := pointMap_some σ (constantModel K) h
  change ∃ h', pointCongr (coefficient_map σ) (pointMap σ (constantModel K) (.some x y h)) =
    .some (σ x) (σ y) h'
  rw [e, pointCongr_some]
  exact ⟨by rw [coefficient_map] at H; exact H, rfl⟩

theorem constantFrobenius_pow_some [CharP K 3] (m : ℕ) {x y : K}
    (h : (constantModel K).toAffine.Nonsingular x y) :
    ∃ h', (constantFrobenius (K := K) ^ m) (.some x y h) =
      .some (x ^ (3 ^ m)) (y ^ (3 ^ m)) h' := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    obtain ⟨H, e⟩ := ih
    obtain ⟨H', e'⟩ := constantFrobenius_some H
    rw [pow_succ' (constantFrobenius (K := K)), AddMonoid.End.coe_mul, Function.comp_apply, e, e']
    simpa only [pow_succ, pow_mul] using
      (show ∃ h', Point.some _ _ H' = Point.some _ _ h' from ⟨H', rfl⟩)

variable (k : Type) [Field k] [Fintype k] [Algebra k K] [Algebra.IsAlgebraic k K]
variable [CharP K 3]

/-- For the arithmetic Frobenius of a finite field, the coefficient action is the
appropriate power of the geometric point map computed on the prime field. -/
theorem galoisFrobenius_eq (h : ℕ) (card : Fintype.card k = 3 ^ h) :
    constantCoefficientAction (FiniteField.frobeniusAlgEquivOfAlgebraic k K).toRingHom =
      constantFrobenius (K := K) ^ h := by
  apply AddMonoid.End.ext
  intro P
  cases P with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | some x y hxy =>
    obtain ⟨_, e⟩ := constantCoefficientAction_some (FiniteField.frobeniusAlgEquivOfAlgebraic k K).toRingHom hxy
    obtain ⟨_, e'⟩ := constantFrobenius_pow_some h hxy
    rw [e, e', Point.some.injEq]
    change x ^ (Fintype.card k) = x ^ (3 ^ h) ∧ y ^ (Fintype.card k) = y ^ (3 ^ h)
    rw [card]
    exact ⟨rfl, rfl⟩

theorem galoisFrobenius_tate_sq [Algebra (ZMod 3) k] (t : tateModule 2 (constantModel K).toAffine.Point) :
    let F := constantCoefficientAction (FiniteField.frobeniusAlgEquivOfAlgebraic k K).toRingHom
    tateModule.map F (tateModule.map F t) = (-3 : ℤ) ^ Module.finrank (ZMod 3) k • t := by
  dsimp only
  have card : Fintype.card k = 3 ^ Module.finrank (ZMod 3) k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  rw [galoisFrobenius_eq k _ card, tateFrobenius_sq]

end
end Fpt.MilneConstant
