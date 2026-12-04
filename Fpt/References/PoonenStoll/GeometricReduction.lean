import Fpt.References.PoonenStoll.ResiduePointAvoidance
import Fpt.Section03.General.ReductionBaseChange

/-! Reduction of points commutes with extension of valued fields,
including extensions whose valuation ring is nondiscrete. -/
namespace Fpt.PoonenStoll
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Fpt.EllipticReduction (pointMap pointMap_some pointCongr pointCongr_some)
noncomputable section
attribute [local instance] Classical.decEq
variable {K L Γ Δ : Type*} [Field K] [Field L]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
variable (v : Valuation K Γ) (w : Valuation L Δ)
variable (W : WeierstrassCurve K) [IsIntegral v.valuationSubring W]

theorem reduction_some_integral [(integralModel v.valuationSubring W).IsElliptic]
    {x y : K} (h : W.toAffine.Nonsingular x y) (hx : v x ≤ 1) :
    ∃ (hy : v y ≤ 1) (hred : (residueModel v W).toAffine.Nonsingular
      (residue _ (⟨x, hx⟩ : v.valuationSubring)) (residue _ (⟨y, hy⟩ : v.valuationSubring))),
      Point.reductionHom v (.some x y h) = .some _ _ hred := by
  have hr := (Affine.some_mem_nonsingularReduction_iff v h hx).mp (by simp)
  exact ⟨_, hr, Point.reductionHom_some_of_valuation_le_one v h hx hr⟩

variable (f : K →+* L) [IsIntegral w.valuationSubring (W.map f)]
variable (i : v.valuationSubring →+* w.valuationSubring) (hi : ∀ x : v.valuationSubring, (i x : L) = f x)
variable (j : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring)
  (hj : ∀ x : v.valuationSubring, j (residue _ x) = residue _ (i x))

include hi hj in
theorem residueModel_map : (residueModel v W).map j = residueModel w (W.map f) := by
  have models : (integralModel v.valuationSubring W).map i = integralModel w.valuationSubring (W.map f) := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective w.valuationSubring L)
    change ((integralModel v.valuationSubring W).map i).map (algebraMap w.valuationSubring L) =
      (integralModel w.valuationSubring (W.map f)).map (algebraMap w.valuationSubring L)
    rw [WeierstrassCurve.map_map]
    have comp : (algebraMap w.valuationSubring L).comp i = f.comp (algebraMap v.valuationSubring K) :=
      RingHom.ext hi
    rw [comp, ← WeierstrassCurve.map_map]
    exact congrArg (·.map f) (baseChange_integralModel_eq v.valuationSubring W) |>.trans
      (baseChange_integralModel_eq w.valuationSubring (W.map f)).symm
  unfold residueModel
  have square : j.comp (residue v.valuationSubring) = (residue w.valuationSubring).comp i :=
    RingHom.ext hj
  rw [← models, WeierstrassCurve.map_map, WeierstrassCurve.map_map, square]

include hi hj in
theorem geometric_reduction_pointMap
    [(integralModel v.valuationSubring W).IsElliptic]
    [(integralModel w.valuationSubring (W.map f)).IsElliptic]
    (int : ∀ x : K, w (f x) ≤ 1 ↔ v x ≤ 1) (P : W.toAffine.Point) :
    Point.reductionHom w (pointMap f W P) =
      pointCongr (residueModel_map v w W f i hi j hj)
        (pointMap j (residueModel v W) (Point.reductionHom v P)) := by
  cases P with
  | zero => simp only [← Point.zero_def, map_zero]
  | some x y h =>
    obtain ⟨h', he⟩ := pointMap_some f W h
    rw [he]
    by_cases hx : v x ≤ 1
    · obtain ⟨hy, hr, red⟩ := reduction_some_integral v W h hx
      obtain ⟨hy', hr', red'⟩ := reduction_some_integral w (W.map f) h' ((int x).mpr hx)
      rw [red, red']
      obtain ⟨_, hmap⟩ := pointMap_some j (residueModel v W) hr
      rw [hmap, pointCongr_some, Point.some.injEq]
      have coord (t : K) (h₁ : v t ≤ 1) (h₂ : w (f t) ≤ 1) :
          residue _ (⟨f t, h₂⟩ : w.valuationSubring) = j (residue _ (⟨t, h₁⟩ : v.valuationSubring)) :=
        (congrArg (residue _) (Subtype.ext (hi ⟨t,h₁⟩).symm)).trans (hj ⟨t,h₁⟩).symm
      exact ⟨coord x hx _, coord y hy _⟩
    · rw [Point.reductionHom_some_of_one_lt v h (lt_of_not_ge hx),
          Point.reductionHom_some_of_one_lt w h' (lt_of_not_ge (fun H => hx ((int x).mp H))),
          map_zero, map_zero]

end
end Fpt.PoonenStoll
