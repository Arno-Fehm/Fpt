import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian

/-! Smooth dense opens of geometrically integral curves over perfect fields. -/

noncomputable section

namespace Fpt.Rosen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

private theorem geometricallyIntegral_openImmersion {k : Type u} [Field k]
    {U X : Scheme.{u}} [Nonempty U] (i : U ⟶ X) [IsOpenImmersion i]
    (f : X ⟶ Spec (CommRingCat.of k)) [GeometricallyIntegral f] :
    GeometricallyIntegral (i ≫ f) := by
  constructor
  intro E _ y Z fst snd hpb
  let p := pullback.fst f y
  let : Surjective y := ⟨fun z => ⟨(⊥ : PrimeSpectrum E), Subsingleton.elim _ _⟩⟩
  let : Surjective p := inferInstanceAs (Surjective (pullback.fst f y))
  let : IsIntegral (pullback f y) := GeometricallyIntegral.geometrically_isIntegral y _ _
    (.of_hasPullback f y)
  let : Nonempty ↥(pullback i p) :=
    ⟨((pullback.fst i p).surjective (Classical.choice ‹Nonempty U›)).choose⟩
  let : IsIntegral (pullback i p) := isIntegral_of_isOpenImmersion (pullback.snd i p)
  exact IsIntegral.of_isIso ((pullbackRightPullbackFstIso f y i) ≪≫ hpb.isoPullback.symm).hom

private theorem dimension_one_open {X : Scheme.{u}} [IsIntegral X] [JacobsonSpace X]
    (U : X.Opens) (hgeneric : genericPoint X ∈ U) (hdim : topologicalKrullDim X = 1) :
    topologicalKrullDim U = 1 := by
  let η : ↥(U : Scheme.{u}) := ⟨genericPoint X, hgeneric⟩
  let : Nonempty U := ⟨η⟩
  let : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  refine le_antisymm (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim.le) ?_
  have hnotclosed : ¬ IsClosed ({genericPoint X} : Set X) := by
    intro hclosed
    have hsingleton : ({genericPoint X} : Set X) = Set.univ :=
      hclosed.closure_eq.symm.trans (genericPoint_spec X).def
    let : Subsingleton X := ⟨fun x y =>
      (Set.mem_singleton_iff.mp (hsingleton.symm ▸ Set.mem_univ x)).trans
        (Set.mem_singleton_iff.mp (hsingleton.symm ▸ Set.mem_univ y)).symm⟩
    have hzero := topologicalKrullDim_zero_of_discreteTopology X
    exact not_le_of_gt zero_lt_one (hdim ▸ hzero)
  obtain ⟨x, hxU, hxClosed⟩ := nonempty_inter_closedPoints ⟨genericPoint X, hgeneric⟩
    U.2.isLocallyClosed
  let xU : ↥(U : Scheme.{u}) := ⟨x, hxU⟩
  have hxClosed' : IsClosed ({x} : Set X) := hxClosed
  have hxUClosed : IsClosed ({xU} : Set U) := by
    have heq : ({xU} : Set U) = U.ι ⁻¹' {x} := by
      ext z : 1
      change (z = xU) ↔ U.ι z = x
      rw [← show U.ι xU = x from rfl]
      exact U.ι.isOpenEmbedding.injective.eq_iff.symm
    rw [heq]
    exact hxClosed'.preimage U.ι.continuous
  have hne : η ≠ xU := fun heq => hnotclosed (by
    have h : genericPoint X = x := congrArg U.ι heq
    rwa [h])
  let Z : IrreducibleCloseds U := ⟨{xU}, isIrreducible_singleton, hxUClosed⟩
  let W : IrreducibleCloseds U := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
  have hlt : Z < W := lt_of_le_of_ne (Set.subset_univ _) fun h => hne (by
    have hη : η ∈ W := Set.mem_univ _
    rw [← h] at hη
    exact Set.mem_singleton_iff.mp hη)
  let chain : LTSeries (IrreducibleCloseds U) := (RelSeries.singleton _ W).cons Z hlt
  simpa [topologicalKrullDim] using (Order.le_krullDim_iff (n := 1)).mpr ⟨chain, rfl⟩

/-- A geometrically integral curve of finite type over a perfect field has a
smooth geometrically integral open subscheme of dimension one. -/
theorem exists_smooth_curve_open {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    [GeometricallyIntegral f] (hdim : topologicalKrullDim X = 1) :
    ∃ (U : Scheme.{u}) (i : U ⟶ X), IsOpenImmersion i ∧ Smooth (i ≫ f) ∧
      GeometricallyIntegral (i ≫ f) ∧ topologicalKrullDim U = 1 := by
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  let : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    inferInstance
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let U := f.smoothLocus
  have hgeneric : genericPoint X ∈ U := f.genericPoint_mem_smoothLocus_of_perfectField
  let : Nonempty U := ⟨⟨genericPoint X, hgeneric⟩⟩
  refine ⟨U, U.ι, inferInstance, ?_, geometricallyIntegral_openImmersion U.ι f,
    dimension_one_open U hgeneric hdim⟩
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  apply top_unique
  intro x _
  change U.ι x ∈ U
  exact x.property

/-- A restriction of a finite type scheme over a field to an open subscheme is quasi-compact. -/
theorem quasiCompact_comp_openImmersion_of_field {k : Type u} [Field k]
    {U X : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f] :
    QuasiCompact (i ≫ f) := by
  let : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  let : NoetherianSpace U := i.isOpenEmbedding.isInducing.noetherianSpace
  infer_instance

end Fpt.Rosen
