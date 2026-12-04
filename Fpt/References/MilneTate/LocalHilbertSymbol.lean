import Fpt.References.MilneLocalEuler.LocalFields
import Fpt.References.MilneTate.LocalHilbertCriterion
import Nyll.ClassFieldTheory.Theorems.HilbertSymbols.LocalHilbertPairingExists

/-! The local quadratic Hilbert pairing on the square classes of Fpt's
completed fields, also after finite extension. Its value is trivial
precisely on the binary norm form, and in that case the continuous
cohomological Brauer cup vanishes. -/
namespace Fpt.MilneTate
open Fpt.CompletedPlace Fpt.MilneLocalEuler ClassFieldTheory ValuativeRel IsUltrametricDist
open scoped NNReal
noncomputable section

private theorem hilbert_proper_field (L : Type*) [NontriviallyNormedField L]
    [IsUltrametricDist L] [ProperSpace L] [CharP L 3] :
    ∃ B : HilbertPairing L 2, B.IsLocalHilbertPairing := by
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
  apply exists_localHilbertPairing
  · intro h
    have := (CharP.cast_eq_zero_iff L 3 2).mp h
    omega
  · exact ⟨-1,(mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one 3 (by decide))⟩

/-- Every finite extension of every completed place, including the place
at infinity, has the nondegenerate quadratic norm-residue pairing. -/
theorem exists_hilbert_at_place {k : Type} [Field k] [CharP k 3] [Finite k]
    (P : Place k) (L : Type*) [Field L] [Algebra (FieldAt P) L] [FiniteDimensional (FieldAt P) L] :
    ∃ B : HilbertPairing L 2, B.IsLocalHilbertPairing := by
  let K := FieldAt P
  let v : Valuation K Γ := Valued.v
  letI : CharP K 3 := charP_of_injective_ringHom (inclusion P).injective 3
  letI : CharP L 3 := ((algebraMap K L).charP_iff_charP 3).mp inferInstance
  letI : v.IsNontrivial := valuation_nontrivial P
  letI : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  letI := Valued.toNontriviallyNormedField K Γ
  letI : IsDiscreteValuationRing v.integer := integers_dvr P
  letI : Finite (IsLocalRing.ResidueField v.integer) := by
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
  exact hilbert_proper_field L

end
end Fpt.MilneTate
