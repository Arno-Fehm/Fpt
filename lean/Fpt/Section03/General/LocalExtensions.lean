import Fpt.Section03.General.LocalResidue
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-! The spectral valuation of a finite extension of a completed finite
place. Its valuation ring is a DVR with finite residue field, and every
automorphism over the completed base field preserves its valuation. -/

namespace Fpt.CompletedPlace
noncomputable section
open Polynomial NNReal IsUltrametricDist

private theorem spectral_local_model (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [ProperSpace K] (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] :
    ∃ w : Valuation L ℝ≥0, IsDiscreteValuationRing w.integer ∧
      Finite (IsLocalRing.ResidueField w.integer) ∧ (∀ (σ : L ≃ₐ[K] L) (x : L), w (σ x)=w x) ∧
      (∀ x : K, w (algebraMap K L x)=‖x‖₊) ∧ ∀ x : L, (w x:ℝ)=spectralNorm K L x := by
  let := spectralNorm.nontriviallyNormedField K L
  let := spectralNorm.normedSpace K L
  let : ProperSpace L := FiniteDimensional.proper K L
  let : IsUltrametricDist L :=
    isUltrametricDist_iff_isNonarchimedean_norm.mpr (isNonarchimedean_spectralNorm (K:=K) (L:=L))
  let := NormedField.toValued (K:=L)
  let w : Valuation L ℝ≥0 := NormedField.valuation
  let : (Valued.v : Valuation L ℝ≥0).RankOne :=
    inferInstanceAs (NormedField.valuation (K:=L)).RankOne
  have hcompact : CompactSpace w.integer := by
    rw [←isCompact_univ_iff,Subtype.isCompact_iff,Set.image_univ,Subtype.range_coe_subtype]
    convert isCompact_closedBall (0:L) 1 using 1
    ext x
    change ‖x‖₊≤1 ↔ x∈Metric.closedBall 0 1
    simp [Metric.mem_closedBall,←NNReal.coe_le_coe]
  have hp := (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K:=L) (Γ₀:=ℝ≥0)).mp hcompact
  refine ⟨w,hp.2.1,hp.2.2,fun σ x => ?_,fun x => ?_,fun _ => rfl⟩
  · apply NNReal.eq
    exact (spectralNorm_eq_of_equiv σ x).symm
  · apply NNReal.eq
    exact spectralNorm_extends x

theorem valuation_nontrivial {k : Type} [Field k] (P : Place k) :
    (Valued.v : Valuation (FieldAt P) Γ).IsNontrivial := by
  obtain ⟨π,hπ⟩ := uniformizer P
  apply (Valuation.isNontrivial_iff_exists_lt_one _).mpr
  refine ⟨π,?_,?_⟩
  · intro e
    rw [e,map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  · rw [hπ,WithZero.exp_lt_one_iff]
    decide

instance integers_dvr {k : Type} [Field k] (P : Place k) :
    IsDiscreteValuationRing (integers (FieldAt P)) := by
  let := valuation_nontrivial P
  exact inferInstanceAs (IsDiscreteValuationRing (Valued.v : Valuation (FieldAt P) Γ).valuationSubring)

/-- The spectral norm of an algebraic element over a completed place. -/
def placeSpectral {k : Type} [Field k] (P : Place k) (L : Type*) [Field L] [Algebra (FieldAt P) L]
    (x : L) : ℝ := by
  let K := FieldAt P
  let v : Valuation K Γ := Valued.v
  let : v.IsNontrivial := valuation_nontrivial P
  let : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  let := Valued.toNontriviallyNormedField K Γ
  exact spectralNorm K L x

theorem placeSpectral_map {k : Type} [Field k] (P : Place k) {L M : Type*} [Field L] [Field M]
    [Algebra (FieldAt P) L] [Algebra (FieldAt P) M] (f : L →ₐ[FieldAt P] M) (x : L) :
    placeSpectral P M (f x)=placeSpectral P L x := by
  simp only [placeSpectral,spectralNorm,minpoly.algHom_eq f f.injective x]

/-- The canonical valuation on a finite extension has finite residue field
and is the spectral norm, compatibly in towers. -/
theorem finite_extension_spectral {k : Type} [Field k] [Finite k] (ν : FinitePlace k)
    (L : Type*) [Field L] [Algebra (FieldAt (some ν : Place k)) L]
    [FiniteDimensional (FieldAt (some ν : Place k)) L] :
    ∃ w : Valuation L ℝ≥0, IsDiscreteValuationRing w.integer ∧
      Finite (IsLocalRing.ResidueField w.integer) ∧
      (∀ (σ : L ≃ₐ[FieldAt (some ν : Place k)] L) (x : L), w (σ x)=w x) ∧
      (∀ x : FieldAt (some ν : Place k),
        (w (algebraMap _ L x)≤1 ↔ Valued.v x≤1) ∧ (w (algebraMap _ L x)=1 ↔ Valued.v x=1)) ∧
      ∀ x : L, (w x:ℝ)=placeSpectral (some ν : Place k) L x := by
  let P : Place k := some ν
  let K := FieldAt P
  let v : Valuation K Γ := Valued.v
  let : v.IsNontrivial := valuation_nontrivial P
  let : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  let := Valued.toNontriviallyNormedField K Γ
  let : IsDiscreteValuationRing v.integer := integers_dvr P
  let : Finite (IsLocalRing.ResidueField v.integer) := finite_completed_residue ν
  let : ProperSpace K := (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
    (K:=K) (Γ₀:=Γ)).mpr ⟨inferInstance,inferInstance,inferInstance⟩
  obtain ⟨w,hD,hF,hσ,he,hn⟩ := spectral_local_model K L
  refine ⟨w,hD,hF,hσ,fun x => ?_,hn⟩
  rw [he]
  exact ⟨NNReal.coe_le_coe.symm.trans Valued.toNormedField.norm_le_one_iff,
    NNReal.coe_eq_one.symm.trans Valued.toNormedField.norm_eq_one_iff⟩

theorem finite_extension_valuation_extending {k : Type} [Field k] [Finite k] (ν : FinitePlace k)
    (L : Type*) [Field L] [Algebra (FieldAt (some ν : Place k)) L]
    [FiniteDimensional (FieldAt (some ν : Place k)) L] :
    ∃ w : Valuation L ℝ≥0, IsDiscreteValuationRing w.integer ∧
      Finite (IsLocalRing.ResidueField w.integer) ∧
      (∀ (σ : L ≃ₐ[FieldAt (some ν : Place k)] L) (x : L), w (σ x)=w x) ∧
      ∀ x : FieldAt (some ν : Place k),
        (w (algebraMap _ L x)≤1 ↔ Valued.v x≤1) ∧ (w (algebraMap _ L x)=1 ↔ Valued.v x=1) := by
  obtain ⟨w,hD,hF,hσ,he,_⟩ := finite_extension_spectral ν L
  exact ⟨w,hD,hF,hσ,he⟩

theorem finite_extension_valuation {k : Type} [Field k] [Finite k] (ν : FinitePlace k)
    (L : Type*) [Field L] [Algebra (FieldAt (some ν : Place k)) L]
    [FiniteDimensional (FieldAt (some ν : Place k)) L] :
    ∃ w : Valuation L ℝ≥0, IsDiscreteValuationRing w.integer ∧
      Finite (IsLocalRing.ResidueField w.integer) ∧
      ∀ (σ : L ≃ₐ[FieldAt (some ν : Place k)] L) (x : L), w (σ x)=w x := by
  obtain ⟨w,hD,hF,hσ,_⟩ := finite_extension_valuation_extending ν L
  exact ⟨w,hD,hF,hσ⟩

end
end Fpt.CompletedPlace
