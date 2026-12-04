import Fpt.References.MilneLocalEuler.LocalFieldsInfinity
import Fpt.References.MilneLocalEuler.SquareClassesLocal

/-! Every finite extension of every completed place of the rational
function field over a finite field of characteristic three has four
square classes. This includes the place at infinity. -/

namespace Fpt.MilneLocalEuler
noncomputable section
open Fpt.CompletedPlace ValuativeRel IsLocalRing IsUltrametricDist
open scoped NNReal

private theorem squareClasses_proper_field (L : Type*) [NontriviallyNormedField L]
    [IsUltrametricDist L] [ProperSpace L] [CharP L 3] : Nat.card (squareClasses L) = 4 := by
  letI := NormedField.toValued (K := L)
  let v : Valuation L ℝ≥0 := Valued.v
  letI : ValuativeRel L := .ofValuation v
  letI : v.Compatible := .ofValuation v
  letI : IsValuativeTopology L := IsValuativeTopology.of_zero (by
    intro s
    rw [Valued.mem_nhds_zero (Γ₀ := ℝ≥0)]
    simpa only [sub_zero] using v.exists_setOfPred_restrict_le_iff (0:L) s)
  letI : v.RankOne := inferInstanceAs (NormedField.valuation (K := L)).RankOne
  letI : IsNonarchimedeanLocalField L :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := (isNontrivial_iff_isNontrivial v).mpr inferInstance }
  apply card_squareClasses_localField
  have ho : (3 : 𝒪[L]) = 0 := Subtype.ext (CharP.cast_eq_zero L 3)
  have hr : (3 : 𝓀[L]) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (residue 𝒪[L]) ho
  rw [CharP.ringChar_of_prime_eq_zero (by decide : Nat.Prime 3) hr]
  decide

/-- The local square-class count at any place, also after finite extension. -/
theorem card_squareClasses_extension {k : Type} [Field k] [Finite k] [CharP k 3]
    (P : Place k) (L : Type*) [Field L] [Algebra (FieldAt P) L] [FiniteDimensional (FieldAt P) L] :
    Nat.card (squareClasses L) = 4 := by
  let K := FieldAt P
  let v : Valuation K Γ := Valued.v
  letI : CharP K 3 := charP_of_injective_ringHom (inclusion P).injective 3
  letI : CharP L 3 := ((algebraMap K L).charP_iff_charP 3).mp inferInstance
  letI : v.IsNontrivial := valuation_nontrivial P
  letI : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  letI := Valued.toNontriviallyNormedField K Γ
  letI : IsDiscreteValuationRing v.integer := integers_dvr P
  letI : Finite (ResidueField v.integer) := by
    cases P with
    | none => exact finite_infinity_residue
    | some ν => exact finite_completed_residue ν
  letI : ProperSpace K := (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
    (K:=K) (Γ₀:=Γ)).mpr ⟨inferInstance,inferInstance,inferInstance⟩
  letI := spectralNorm.nontriviallyNormedField K L
  letI := spectralNorm.normedSpace K L
  letI : ProperSpace L := FiniteDimensional.proper K L
  letI : IsUltrametricDist L :=
    isUltrametricDist_iff_isNonarchimedean_norm.mpr (isNonarchimedean_spectralNorm (K:=K) (L:=L))
  exact squareClasses_proper_field L

theorem finite_squareClasses_extension {k : Type} [Field k] [Finite k] [CharP k 3]
    (P : Place k) (L : Type*) [Field L] [Algebra (FieldAt P) L] [FiniteDimensional (FieldAt P) L] :
    Finite (squareClasses L) :=
  Nat.finite_of_card_ne_zero (by rw [card_squareClasses_extension P L]; decide)

end
end Fpt.MilneLocalEuler
