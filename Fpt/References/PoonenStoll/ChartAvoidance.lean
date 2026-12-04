import Fpt.References.PoonenStoll.ChartExceptions
import Fpt.References.PoonenStoll.ResiduePointAvoidance

/-! Simultaneous avoidance of zeros and poles by translating a torsor
point by an elliptic point rational over the local field. -/
namespace Fpt.PoonenStoll
open Fpt.CharThree WeierstrassCurve Polynomial
noncomputable section
attribute [local instance] Classical.decEq
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) (W : WeierstrassCurve K)
  [WeierstrassCurve.IsIntegral v.valuationSubring W]
  [(WeierstrassCurve.integralModel v.valuationSubring W).IsElliptic]
  [HenselianLocalRing v.valuationSubring] [Finite (IsLocalRing.ResidueField v.valuationSubring)]
variable {k ι : Type} [Field k] (a b : k) (s : Finset ι) (A B : ι → k[X])

theorem exists_local_translate_with_nonzero_chart_values
    (embed : (residueModel v W).toAffine.Point → (shortModel a b).toAffine.Point)
    (inj : Function.Injective embed) (P : (shortModel a b).toAffine.Point)
    (nonzero : ∀ i ∈ s, A i ≠ 0 ∨ B i ≠ 0)
    (large : 4 * (2 * (∑ i ∈ s, max (2 * (A i).natDegree) (3 + 2 * (B i).natDegree)) + 2)
      ≤ Nat.card (IsLocalRing.ResidueField v.valuationSubring)) :
    ∃ (R : W.toAffine.Point) (x y : k) (h : (shortModel a b).toAffine.Nonsingular x y),
      P + embed (Affine.Point.reductionHom v R) = .some x y h ∧
      ∀ i ∈ s, (A i).eval x + y * (B i).eval x ≠ 0 := by
  have size := chartExceptions_card a b s A B
  have room : 4 * ((chartExceptions a b s A B).card + 1) ≤ Nat.card (IsLocalRing.ResidueField v.valuationSubring) :=
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right size 1)).trans large
  obtain ⟨R, hR⟩ := exists_local_translate_avoiding v W embed inj P (chartExceptions a b s A B) room
  exact ⟨R, exists_coordinates_of_notMem_chartExceptions a b s A B nonzero hR⟩

end
end Fpt.PoonenStoll
