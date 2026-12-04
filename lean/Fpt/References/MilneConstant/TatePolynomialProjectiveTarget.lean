import Fpt.References.MilneConstant.TateFiniteLinearProjection
import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
import WeilConjectures.AlgebraicGeometry.DimensionAffineOpenCover
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! The integral target of the finite projection and its dimension. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TopologicalSpace

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map.AlgebraicGeometry.ProjSpace
  (awayChartEquiv)

/-- Polynomial projective space is integral. -/
theorem isIntegral_projPolynomial (k : Type u) [Field k] (d : ℕ) :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k)) := by
  let G := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k
  let Y := Proj G
  let ξ : ProjectiveSpectrum G :=
    { asHomogeneousIdeal := ⊥
      isPrime := show (⊥ : Ideal (MvPolynomial (Fin (d + 1)) k)).IsPrime from inferInstance
      not_irrelevant_le := by
        intro h
        have hmem := HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : (0 : ℕ) < 1)
          (MvPolynomial.X_mem_homogeneousSubmodule_one k (0 : Fin (d + 1)))
        have hx := h hmem
        change MvPolynomial.X (0 : Fin (d + 1)) ∈
          (⊥ : Ideal (MvPolynomial (Fin (d + 1)) k)) at hx
        exact MvPolynomial.X_ne_zero (0 : Fin (d + 1)) (Ideal.mem_bot.mp hx) }
  have hξ : closure ({ξ} : Set (ProjectiveSpectrum G)) = Set.univ := by
    obtain ⟨s, hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus G _).mp
      (isClosed_closure (s := ({ξ} : Set (ProjectiveSpectrum G))))
    have hξs : ξ ∈ ProjectiveSpectrum.zeroLocus G s :=
      hs ▸ subset_closure (by simp)
    rw [hs]
    apply Set.eq_univ_of_forall
    intro x g hg
    exact (show (⊥ : HomogeneousIdeal G) ≤ x.asHomogeneousIdeal from bot_le) (hξs hg)
  have : IrreducibleSpace Y := by
    change IrreducibleSpace (ProjectiveSpectrum G)
    apply (irreducibleSpace_def _).2
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum G))
    exact hξ ▸ (isIrreducible_singleton (x := ξ)).closure
  let C := (ProjSpace.affineOpenCover k d).openCover
  haveI : ∀ i, IsReduced (C.X i) := by
    intro i
    change Fin (d + 1) at i
    let e := (awayChartEquiv (S := k) d i).symm.toRingEquiv
    haveI : IsDomain (HomogeneousLocalization.Away G (MvPolynomial.X i)) :=
      Function.Injective.isDomain e.toRingHom e.injective
    change IsReduced (Spec (.of (HomogeneousLocalization.Away G (MvPolynomial.X i))))
    infer_instance
  have : IsReduced Y := IsReduced.of_openCover Y C
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- Polynomial projective space on `d+1` homogeneous coordinates has dimension `d`. -/
theorem topologicalKrullDim_projPolynomial (k : Type u) [Field k] (d : ℕ) :
    topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k)) = d := by
  let G := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k
  let Y := Proj G
  let U (i : Fin (d + 1)) := Proj.basicOpen G (MvPolynomial.X i)
  have hU : ⨆ i, U i = ⊤ :=
    Proj.iSup_basicOpen_eq_top' G (MvPolynomial.X : Fin (d + 1) → _)
      (fun i => ⟨1, MvPolynomial.isHomogeneous_X k i⟩)
      (MvPolynomial.adjoin_range_X_eq_top (Fin (d + 1)) k)
  let A (i : Fin (d + 1)) := MvPolynomial {j : Fin (d + 1) // j ≠ i} k
  have eU (i : Fin (d + 1)) : (U i).toScheme ≅ Spec (.of (A i)) :=
    Proj.basicOpenIsoSpec G _ (ProjSpace.X_mem_one k d i) one_pos ≪≫
      Scheme.Spec.mapIso (awayChartEquiv (S := k) d i).toRingEquiv.toCommRingCatIso.op
  have : IsIntegral Y := isIntegral_projPolynomial k d
  change topologicalKrullDim Y = d
  rw [← Y.dim_eq_topologicalKrullDim,
    Scheme.dim_eq_iSup_ringKrullDim_of_affineOpenCover Y U hU _ eU]
  have hA (i : Fin (d + 1)) : ringKrullDim (A i) = d := by
    change ringKrullDim (MvPolynomial {j : Fin (d + 1) // j ≠ i} k) = d
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = i)]
    simp
  simp [hA]

/-- A finite map to an irreducible target of the same finite dimension is surjective. -/
theorem surjective_of_finite_of_topologicalKrullDim_eq {X Y : Scheme.{u}}
    [IrreducibleSpace Y] (q : X ⟶ Y) [IsFinite q]
    (hY : topologicalKrullDim Y ≠ ⊤)
    (hXY : topologicalKrullDim X = topologicalKrullDim Y) : Surjective q := by
  have hfin : IsFinite (q.toImage ≫ q.imageι) := by
    rw [q.toImage_imageι]
    infer_instance
  have : IsFinite q.toImage := IsFinite.of_comp _ q.imageι
  have : Surjective q.toImage := by
    refine ⟨?_⟩
    apply Set.range_eq_univ.mp
    have hd := q.toImage.denseRange
    have hc : IsClosed (Set.range q.toImage) := by
      rw [← Set.image_univ]
      exact q.toImage.isClosedMap _ isClosed_univ
    exact hc.closure_eq.symm.trans hd.closure_range
  have hi := q.imageι.isClosedEmbedding.isInducing.surjective_of_topologicalKrullDim_eq
    q.imageι.isClosedEmbedding.isClosed_range hY
    (q.toImage.topologicalKrullDim_eq_of_surjective.symm.trans hXY)
  have : Surjective (q.toImage ≫ q.imageι) := ⟨by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp]
    exact hi.comp (Surjective.surj (f := q.toImage))⟩
  rwa [q.toImage_imageι] at this

end

end Fpt.MilneConstant

