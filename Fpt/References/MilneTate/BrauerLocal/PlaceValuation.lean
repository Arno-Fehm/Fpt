import Fpt.References.MilneLocalEuler.LocalFields

/-! The valuative structure of a completed place, with its given topology and
its given discrete valuation, including the place at infinity. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.CompletedPlace ValuativeRel IsLocalRing
open scoped NNReal
noncomputable section
variable {k : Type} [Field k] [Finite k] (p : Place k)

def placeValuativeRel : ValuativeRel (FieldAt p) :=
  .ofValuation (Valued.v : Valuation (FieldAt p) Γ)

local instance : ValuativeRel (FieldAt p) := placeValuativeRel p

theorem placeValuation_surjective :
    Function.Surjective (Valued.v : Valuation (FieldAt p) Γ) := by
  intro y
  rcases GroupWithZero.eq_zero_or_unit y with (rfl | ⟨u, rfl⟩)
  · exact ⟨0, map_zero _⟩
  · obtain ⟨π, hπ⟩ := uniformizer p
    refine ⟨π ^ (-WithZero.log u.val), ?_⟩
    simp [hπ, WithZero.exp_log]

theorem placeIsLocalField : IsNonarchimedeanLocalField (FieldAt p) := by
  let K := FieldAt p
  let v : Valuation K Γ := Valued.v
  letI : v.Compatible := .ofValuation v
  letI : v.IsNontrivial := valuation_nontrivial p
  letI : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  letI := Valued.toNontriviallyNormedField K Γ
  letI : IsDiscreteValuationRing v.integer := integers_dvr p
  letI : Finite (ResidueField v.integer) := by
    cases p with
    | none => exact Fpt.MilneLocalEuler.finite_infinity_residue
    | some ν => exact finite_completed_residue ν
  letI : ProperSpace K := (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
    (K := K) (Γ₀ := Γ)).mpr ⟨inferInstance, inferInstance, inferInstance⟩
  refine { toIsValuativeTopology := ?_, toLocallyCompactSpace := inferInstance,
           toIsNontrivial := (isNontrivial_iff_isNontrivial v).mpr inferInstance }
  apply IsValuativeTopology.of_zero
  intro s
  rw [Valued.mem_nhds_zero (Γ₀ := Γ)]
  simpa only [sub_zero] using v.exists_setOfPred_restrict_le_iff (0:K) s

end
end Fpt.MilneTate.BrauerLocal
