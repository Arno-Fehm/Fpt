import Fpt.References.PoonenStoll.FiniteSupportPlaceStages
import Fpt.References.MilneGoodReduction.ResidueAction
import Fpt.Section03.General.PlaceRestriction

/-! Inertia fixes the local unramified layer in which a finite global
stage embeds away from its exceptional places. -/
namespace Fpt.MilneDuality
open Fpt.CompletedPlace Fpt.MilneGoodReduction Fpt.MilneTate.BrauerStage
open Fpt.BrauerReciprocity Fpt.PoonenStoll Polynomial IntermediateField TauCeti
open scoped ValuativeRel NNReal
noncomputable section

private theorem value_eq_one_of_fixed_power {L : Type*} [Field L]
    (w : Valuation L ℝ≥0) {x : L} (hx : x ≠ 0) {m : ℕ} (hm : 1 < m)
    (fixed : x ^ m = x) : w x = 1 := by
  have valFixed : w x ^ m = w x := (map_pow w x m).symm.trans (congrArg w fixed)
  have h : w x ^ (m - 1) = 1 := by
    apply mul_right_cancel₀ ((w.pos_iff.mpr hx).ne')
    rw [← pow_succ, Nat.sub_add_cancel hm.le, valFixed, one_mul]
  exact (pow_eq_one_iff_of_nonneg (by positivity) (Nat.sub_ne_zero_of_lt hm)).mp h

variable {k : Type} [Field k] [CharP k 3] [Finite k]

set_option maxHeartbeats 1500000 in
theorem inertia_restrict_unramifiedPlaceStage (ν : FinitePlace k) (n : ℕ) (hn : n ≠ 0)
    (g : absoluteInertia ν) : res (unramifiedPlaceStage (some ν : Place k) n) g.val = 1 := by
  let p : Place k := some ν
  let K := FieldAt p
  let S := SeparableClosure K
  let : ValuativeRel K := Fpt.MilneTate.BrauerLocal.placeValuativeRel p
  let : IsNonarchimedeanLocalField K := Fpt.MilneTate.BrauerLocal.placeIsLocalField p
  let M := unramifiedPlaceStage p n
  let w := levelVal ν M
  let r := res M g.val
  let : CharP K 3 := charP_of_injective_ringHom (inclusion p).injective 3
  let : CharP M 3 := charP_of_injective_ringHom (algebraMap K M).injective 3
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨d, _, hcard⟩ := FiniteField.card k 3
  let m := Nat.card 𝓀[K] ^ n
  have hm : 1 < m := one_lt_pow₀ Finite.one_lt_card hn
  have mpow : m = 3 ^ ((d : ℕ) * (Fpt.MilneTate.curvePlace k p).deg * n) := by
    rw [show m = Nat.card 𝓀[K] ^ n from rfl, place_residueField_card p,
      Nat.card_eq_fintype_card, hcard, ← pow_mul, ← pow_mul, Nat.mul_assoc]
  have resOne : Fpt.LocalRamification.residueAction w (level_invariant ν M) r = 1 :=
    inertia_at_level ν M g.property
  change r = 1
  apply AlgEquiv.coe_toAlgHom_injective
  refine algHom_ext_of_eq_adjoin K (unramifiedExtension_def K S n) ?_
  intro x hx
  let t : M := ⟨x, (unramifiedExtension_def K S n).ge (subset_adjoin K _ hx)⟩
  rw [Polynomial.mem_rootSet_of_injective (algebraMap K S).injective
      (FiniteField.X_pow_card_pow_sub_X_ne_zero K hn Finite.one_lt_card),
    map_sub, map_pow, aeval_X, sub_eq_zero] at hx
  have hxPow : t ^ m = t := Subtype.ext hx
  change r t = t
  have hxInt : w t ≤ 1 := by
    by_cases hz : t = 0
    · rw [hz, map_zero]; positivity
    · exact (value_eq_one_of_fixed_power w hz hm hxPow).le
  have deltaLt := (trivial_residue_action_iff w (level_invariant ν M) r).mp resOne ⟨t, hxInt⟩
  change w (r t - t) < 1 at deltaLt
  apply sub_eq_zero.mp
  by_contra hd
  have deltaPow : (r t - t) ^ m = r t - t := by
    have h := map_sub (iterateFrobenius M 3 ((d : ℕ) * (Fpt.MilneTate.curvePlace k p).deg * n)) (r t) t
    simp only [iterateFrobenius_def, ← mpow] at h
    exact h.trans (congrArg₂ (· - ·) (((map_pow r t m).symm).trans (congrArg r hxPow)) hxPow)
  exact (not_lt_of_ge (value_eq_one_of_fixed_power w hd hm deltaPow).ge) deltaLt

end
end Fpt.MilneDuality
