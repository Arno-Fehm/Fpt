import Fpt.References.MilneConstant.TateAmpleUnitDimension
import Fpt.References.MilneConstant.TateBoundedCubePresentation
import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjPresentationFiniteToProjPullbackSectionEqZeroIff
import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit

/-! Projective presentations of ample modules on proper schemes are finite. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj TopologicalSpace Scheme
open Scheme.Modules

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A proper morphism is finite if an ample line bundle becomes trivial on each
inverse image in an open cover of the target. -/
theorem isFinite_of_isAmple_of_pullback_chart_iso_unit {k : Type u} [Field k]
    {X Y : Scheme.{u}} (t : X ⟶ Spec (.of k)) [IsProper t]
    (L : X.Modules) (hL : IsAmple t L) (q : X ⟶ Y) [IsProper q]
    {I : Type*} (V : I → Y.Opens) (hV : ⨆ i, V i = ⊤)
    (htriv : ∀ i, Nonempty (((Scheme.Modules.pullback (q ⁻¹ᵁ V i).ι).obj L) ≅
      𝟙_ (q ⁻¹ᵁ V i).toScheme.Modules)) : IsFinite q := by
  classical
  by_contra hfin
  have hnlqf : ¬ LocallyQuasiFinite q := fun h => hfin
    (IsFinite.of_isProper_of_locallyQuasiFinite _)
  have hn : ((q.quasiFiniteLocus : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro ht
    apply hnlqf
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    exact Opens.ext (ht.trans Opens.coe_top.symm)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨x, hx, hxc⟩ := IsClosed.exists_closed_singleton
    q.quasiFiniteLocus.isOpen.isClosed_compl hn
  have hxq : ¬ q.QuasiFiniteAt x := fun h => hx (Scheme.Hom.mem_quasiFiniteLocus.mpr h)
  obtain ⟨Z, hZc, hZi, hxZ, hZne, hZfib⟩ :=
    q.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt x hxq
  have hyc : IsClosed ({q.base x} : Set _) := by
    have h := q.isClosedMap _ hxc
    rwa [Set.image_singleton] at h
  rw [hyc.closure_eq] at hZfib
  have hmem : q.base x ∈ ⨆ i, V i := by
    rw [hV]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hmem
  let W := q ⁻¹ᵁ V i
  have hZW : Z ⊆ (W : Set X) := by
    intro y hy
    have hy' : q.base y = q.base x := hZfib hy
    change q.base y ∈ V i
    rwa [hy']
  obtain ⟨e⟩ := htriv i
  let z := hZi.genericPoint
  have hz : closure ({z} : Set X) = Z := hZi.closure_genericPoint hZc
  let J := IdealSheafData.vanishingIdeal (⟨closure {z}, isClosed_closure⟩ : Closeds X)
  let S := J.subscheme
  let j : S ⟶ X := J.subschemeι
  have : IsIntegral S := IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure z
  have hjZ : Set.range j.base = Z := by
    change Set.range J.subschemeι = Z
    rw [J.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
    exact hz
  have hrange : Set.range j.base ⊆ Set.range W.ι.base := by
    rw [hjZ, Scheme.Opens.range_ι]
    exact hZW
  let jW := IsOpenImmersion.lift W.ι j hrange
  have hjW : jW ≫ W.ι = j := IsOpenImmersion.lift_fac W.ι j hrange
  have eL : ((Scheme.Modules.pullback j).obj L) ≅ 𝟙_ S.Modules := by
    rw [← hjW]
    exact ((pullbackComp jW W.ι).symm.app L) ≪≫ (Scheme.Modules.pullback jW).mapIso e ≪≫
      pullbackObjUnitIso jW
  let : S.Over (Spec (.of k)) := ⟨j ≫ t⟩
  have : IsProper (S ↘ Spec (.of k)) := inferInstanceAs (IsProper (j ≫ t))
  have hdim := topologicalKrullDim_eq_zero_of_isAmple_iso_unit (hL.pullback j) eL
  obtain ⟨p, hp⟩ : x ∈ Set.range j.base := by rwa [hjZ]
  have hpclosed : IsClosed ({p} : Set S) := by
    convert hxc.preimage j.continuous using 1
    ext q
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    rw [← hp, j.isClosedEmbedding.injective.eq_iff]
  let C : IrreducibleCloseds S := ⟨{p}, isIrreducible_singleton, hpclosed⟩
  let Whole : IrreducibleCloseds S := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ S, isClosed_univ⟩
  have hWmin : IsMin Whole := Order.krullDim_nonpos_iff_forall_isMin.mp hdim.le Whole
  have hCW : C ≤ Whole := Set.subset_univ _
  have hS : ({p} : Set S) = Set.univ :=
    congrArg (fun V : IrreducibleCloseds S => (V : Set S)) (le_antisymm hCW (hWmin hCW))
  apply hZne
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hxZ)
  intro y hy
  obtain ⟨q, hq⟩ : y ∈ Set.range j.base := by rwa [hjZ]
  have hqp : q = p := Set.mem_singleton_iff.mp (by rw [hS]; trivial)
  exact Set.mem_singleton_iff.mpr (hq.symm.trans (by simpa only [hqp] using hp))

/-- A projective morphism presented by sections of an ample module is finite. -/
theorem isFinite_projPresentation_of_isAmple {k : Type u} [Field k] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) [IsProper t] (L : X.Modules) (hL : IsAmple t L)
    {N : ℕ} (P : L.ProjPresentation t N) : IsFinite P.toProj := by
  have : IsProper (P.toProj ≫ ProjSpace.π k N) := by rw [P.toProj_π]; infer_instance
  have : IsProper P.toProj := IsProper.of_comp P.toProj (ProjSpace.π k N)
  let grading := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  let V (i : Fin (N + 1)) := Proj.basicOpen grading (MvPolynomial.X i)
  refine isFinite_of_isAmple_of_pullback_chart_iso_unit t L hL P.toProj V ?_ ?_
  · exact Proj.iSup_basicOpen_eq_top' grading
      (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k)
      (fun i => ⟨1, MvPolynomial.isHomogeneous_X k i⟩)
      (MvPolynomial.adjoin_range_X_eq_top (Fin (N + 1)) k)
  · intro i
    let W := P.toProj ⁻¹ᵁ V i
    have hFrame : IsFrameOn (P.σ i) W := fun V _ hVW => P.frame i V hVW
    exact hFrame.nonempty_pullback_iso_unit W le_top le_rfl

/-- A bounded power of the symmetric ample module presents a finite projective morphism. -/
theorem exists_bounded_finiteBySections_symmetric_ample_char_three {k : Type u}
    [Field k] [CharP k 3] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
    [GrpObj (Over.mk t)] [IsAbelianVariety (Over.mk t)]
    (L : X.Modules) (hL : IsAmple t L) (hsymm : Nonempty (overPullback ι[Over.mk t] L ≅ L)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ (IsAbelianVariety.dim (Over.mk t) + 1) * 3 ∧
      (L.tensorPow m).FiniteBySections t := by
  have : IsProper t := inferInstanceAs (IsProper (Over.mk t).hom)
  obtain ⟨m, hm, hd, N, ⟨P⟩⟩ :=
    exists_bounded_projPresentation_symmetric_ample_char_three t L hL hsymm
  exact ⟨m, hm, hd, N, P, isFinite_projPresentation_of_isAmple t _ (hL.tensorPow hm) P⟩

end Fpt.MilneConstant
