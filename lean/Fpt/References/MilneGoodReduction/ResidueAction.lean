import Fpt.Section03.General.RamificationGroups

/-! Compatibility of inertia kernels in a tower of finite isometric field
extensions, expressed by the valuation of σ(x)−x for integral x. -/

namespace Fpt.MilneGoodReduction
noncomputable section
open Fpt.LocalRamification IsLocalRing
variable {K L M Γ : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
  [LinearOrderedCommGroupWithZero Γ]

private theorem same_residue_iff (v : Valuation L Γ) (x y : v.integer) :
    residue v.integer x = residue v.integer y ↔ v (x.val-y.val) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

theorem trivial_residue_action_iff (v : Valuation L Γ)
    (hv : ∀ (σ : Gal(L/K)) (x : L), v (σ x) = v x) (g : Gal(L/K)) :
    residueAction v hv g = 1 ↔ ∀ x : v.integer, v (g x.val - x.val) < 1 := by
  constructor
  · intro hg x
    have h := DFunLike.congr_fun hg (residue v.integer x)
    exact (same_residue_iff v (integersAction v hv g x) x).mp h
  · intro hg
    apply RingEquiv.ext
    intro r
    obtain ⟨x,rfl⟩ := residue_surjective (R := v.integer) r
    exact (same_residue_iff v (integersAction v hv g x) x).mpr (hg x)

theorem restrict_trivial_residue_action (v : Valuation L Γ) (w : Valuation M Γ)
    (hv : ∀ (σ : Gal(L/K)) (x : L), v (σ x) = v x)
    (hw : ∀ (σ : Gal(M/K)) (x : M), w (σ x) = w x)
    (j : L →ₐ[K] M) (hj : ∀ x, w (j x) = v x)
    (g : Gal(L/K)) (t : Gal(M/K)) (ht : ∀ x, j (g x) = t (j x))
    (h : residueAction w hw t = 1) : residueAction v hv g = 1 := by
  apply (trivial_residue_action_iff v hv g).mpr
  intro x
  let y : w.integer := ⟨j x.val, by rw [Valuation.mem_integer_iff, hj]; exact x.property⟩
  have hr := (trivial_residue_action_iff w hw t).mp h y
  change w (t (j x.val) - j x.val) < 1 at hr
  rwa [← ht, ← map_sub, hj] at hr

end
end Fpt.MilneGoodReduction
