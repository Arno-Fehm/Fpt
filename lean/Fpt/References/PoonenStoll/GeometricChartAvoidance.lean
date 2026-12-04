import Fpt.References.PoonenStoll.ChartAvoidance
import Fpt.References.PoonenStoll.GeometricReduction

/-! Lift simultaneous nonvanishing on the special fibre to integral
affine coordinates of a translate of a prescribed geometric point. -/
namespace Fpt.PoonenStoll
open Fpt.CharThree WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
open Fpt.EllipticReduction (pointMap pointCongr pointCongr_some)
noncomputable section
attribute [local instance] Classical.decEq
variable {K L Γ Δ : Type} [Field K] [Field L]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]

private theorem affine_lift_of_reduction (w : Valuation L Δ) (V : WeierstrassCurve L)
    [IsIntegral w.valuationSubring V] [(integralModel w.valuationSubring V).IsElliptic]
    {V' : WeierstrassCurve (ResidueField w.valuationSubring)} (eq : residueModel w V = V')
    (P : V.toAffine.Point) {x y : ResidueField w.valuationSubring} (h : V'.toAffine.Nonsingular x y)
    (red : pointCongr eq (Point.reductionHom w P) = .some x y h) :
    ∃ (X Y : w.valuationSubring) (H : V.toAffine.Nonsingular (X : L) (Y : L)),
      P = .some _ _ H ∧ residue _ X = x ∧ residue _ Y = y := by
  cases P with
  | zero => simp only [← Point.zero_def, map_zero] at red; contradiction
  | some t s hs =>
    by_cases ht : w t ≤ 1
    · obtain ⟨hu, hr, hred⟩ := reduction_some_integral w V hs ht
      rw [hred, pointCongr_some, Point.some.injEq] at red
      exact ⟨⟨t, ht⟩, ⟨s, hu⟩, hs, rfl, red⟩
    · rw [Point.reductionHom_some_of_one_lt w hs (lt_of_not_ge ht), map_zero] at red
      contradiction

private theorem pointMap_injective (f : K →+* L) (W : WeierstrassCurve K) :
    Function.Injective (pointMap f W) := by
  letI := f.toAlgebra
  exact Point.map_injective (W' := W.toAffine) (Algebra.ofId K L)

variable (v : Valuation K Γ) (w : Valuation L Δ) (W : WeierstrassCurve K)
  [IsIntegral v.valuationSubring W] [(integralModel v.valuationSubring W).IsElliptic]
  [HenselianLocalRing v.valuationSubring] [Finite (ResidueField v.valuationSubring)]
  (f : K →+* L) [IsIntegral w.valuationSubring (W.map f)] [(integralModel w.valuationSubring (W.map f)).IsElliptic]
  (i : v.valuationSubring →+* w.valuationSubring) (hi : ∀ t : v.valuationSubring, (i t : L) = f t)
  (j : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring)
  (hj : ∀ t : v.valuationSubring, j (residue _ t) = residue _ (i t))
  (int : ∀ t : K, w (f t) ≤ 1 ↔ v t ≤ 1)

include hi hj int in
theorem exists_integral_translate_with_nonzero_chart_values
    {a b : ResidueField w.valuationSubring} (eq : residueModel w (W.map f) = shortModel a b)
    (P : (W.map f).toAffine.Point) {ι : Type} (s : Finset ι) (A B : ι → (ResidueField w.valuationSubring)[X])
    (nonzero : ∀ n ∈ s, A n ≠ 0 ∨ B n ≠ 0)
    (large : 4 * (2 * (∑ n ∈ s, max (2 * (A n).natDegree) (3 + 2 * (B n).natDegree)) + 2)
      ≤ Nat.card (ResidueField v.valuationSubring)) :
    ∃ (R : W.toAffine.Point) (X Y : w.valuationSubring) (H : (W.map f).toAffine.Nonsingular (X : L) (Y : L)),
      P + pointMap f W R = .some _ _ H ∧
      ∀ n ∈ s, (A n).eval (residue _ X) + residue _ Y * (B n).eval (residue _ X) ≠ 0 := by
  let e := pointCongr (residueModel_map v w W f i hi j hj)
  let embed Q := pointCongr eq (e (pointMap j (residueModel v W) Q))
  have inj : Function.Injective embed :=
    (pointCongr eq).injective.comp (e.injective.comp (pointMap_injective j (residueModel v W)))
  obtain ⟨R, x, y, h, hR, hval⟩ := exists_local_translate_with_nonzero_chart_values v W a b s A B
    embed inj (pointCongr eq (Point.reductionHom w P)) nonzero large
  have red : pointCongr eq (Point.reductionHom w (P + pointMap f W R)) = .some x y h := by
    rw [map_add, geometric_reduction_pointMap v w W f i hi j hj int R, map_add]
    exact hR
  obtain ⟨X, Y, H, he, hx, hy⟩ := affine_lift_of_reduction w (W.map f) eq _ h red
  exact ⟨R, X, Y, H, he, hx ▸ hy ▸ hval⟩

end
end Fpt.PoonenStoll
