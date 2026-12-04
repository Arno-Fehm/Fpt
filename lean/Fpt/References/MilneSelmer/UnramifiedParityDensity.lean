import Fpt.References.MilneSelmer.UnramifiedParityUnits
import Mathlib.Topology.Algebra.Field

/-! The global field in a local compositum is dense. In particular every
nonzero value in the completion-level compositum already occurs on a
global field element. -/
namespace Fpt.MilneSelmer
open Fpt.CompletedPlace Fpt.MilneGoodReduction
open scoped NNReal
noncomputable section

section Span
variable {K L T : Type*} [Field K] [Field L] [Field T] [Algebra K T] (j : L →+* T)

abbrev localSpan := IntermediateField.adjoin K (Set.range j)

def intoLocalSpan : L →+* localSpan (K:=K) j :=
  j.codRestrict _ (fun x => IntermediateField.subset_adjoin K _ (Set.mem_range_self x))

theorem intoLocalSpan_generates : IntermediateField.adjoin K (Set.range (intoLocalSpan (K:=K) j)) = ⊤ := by
  apply IntermediateField.lift_injective (localSpan j)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

end Span

theorem denseRange_of_adjoin {F K L T : Type*} [Field F] [Field K] [Field L] [Field T]
    [Algebra F L] [Algebra K T] [TopologicalSpace K] [TopologicalSpace T] [IsTopologicalDivisionRing T]
    (i : F →+* K) (j : L →+* T) (hi : DenseRange i) (hcont : Continuous (algebraMap K T))
    (comm : ∀ x : F, j (algebraMap F L x) = algebraMap K T (i x))
    (hgen : IntermediateField.adjoin K (Set.range j) = ⊤) : DenseRange j := by
  let C := j.fieldRange.topologicalClosure
  have hK (x : K) : algebraMap K T x ∈ C := by
    have hclosed : IsClosed ((algebraMap K T) ⁻¹' (C : Set T)) :=
      j.fieldRange.isClosed_topologicalClosure.preimage hcont
    apply (closure_minimal (t := (algebraMap K T) ⁻¹' (C : Set T)) ?_ hclosed) (hi x)
    rintro _ ⟨s,rfl⟩
    exact j.fieldRange.le_topologicalClosure ⟨algebraMap F L s,comm s⟩
  let D : IntermediateField K T := C.toIntermediateField hK
  have hg : IntermediateField.adjoin K (Set.range j) ≤ D :=
    IntermediateField.adjoin_le_iff.mpr (fun _ hx => j.fieldRange.le_topologicalClosure hx)
  rw [hgen] at hg
  exact fun x => hg (show x ∈ (⊤ : IntermediateField K T) from trivial)

variable {k L : Type} [Field k] [CharP k 3] [Finite k] (ν : FinitePlace k) [Field L] [Algebra (RatFunc k) L]
local notation "Kv" => Completion ν
local notation "Ks" => SeparableClosure Kv

theorem subfieldVal_lift (j : L →+* Ks) [FiniteDimensional Kv (localSpan (K:=Kv) j)]
    (comm : ∀ x : RatFunc k, j (algebraMap (RatFunc k) L x) = algebraMap Kv Ks (inclusion (some ν : Place k) x))
    (b : localSpan (K:=Kv) j) : ∃ x : L,
      subfieldVal ν (localSpan j) (intoLocalSpan j x) = subfieldVal ν (localSpan j) b := by
  let P : Place k := some ν
  let E := localSpan (K:=Kv) j
  let w := subfieldVal ν E
  let f := intoLocalSpan (K:=Kv) j
  let v : Valuation Kv Γ := Valued.v
  let : v.IsNontrivial := valuation_nontrivial P
  let : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  letI := Valued.toNontriviallyNormedField Kv Γ
  letI := spectralNorm.nontriviallyNormedField Kv E
  letI := spectralNorm.normedSpace Kv E
  have base : DenseRange (inclusion P) :=
    UniformSpace.Completion.denseRange_coe.comp (WithVal.equiv P.val).symm.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  have con : Continuous (algebraMap Kv E) := continuous_algebraMap .. 
  have hd : DenseRange f := denseRange_of_adjoin (inclusion P) f base con
    (fun x => Subtype.ext (comm x)) (intoLocalSpan_generates j)
  by_cases hb : b = 0
  · exact ⟨0,by rw [hb,map_zero]⟩
  obtain ⟨x,hx⟩ := hd.mem_nhds (Metric.ball_mem_nhds b (norm_pos_iff.mpr hb))
  have hnorm (x : E) : (w x : ℝ) = ‖x‖ := (finite_extension_spectral ν E).choose_spec.2.2.2.2 x
  refine ⟨x, w.map_eq_of_sub_lt (NNReal.coe_lt_coe.mp ?_)⟩
  rw [hnorm,hnorm]
  exact Metric.mem_ball.mp hx

end
end Fpt.MilneSelmer
