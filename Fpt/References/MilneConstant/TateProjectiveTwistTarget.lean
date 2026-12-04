import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth
import WeilConjectures.AlgebraicGeometry.DimensionAffineOpenCover
import WeilConjectures.AlgebraicGeometry.Modules.Ample
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Geometry of the projective space used for the finite linear projection. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory TopologicalSpace Scheme.Modules
open ProjectiveSpace

universe u

noncomputable section

private abbrev coordinates (d : ℕ) : Type u := ULift.{u} (Fin (d + 1))

variable (k : Type u) [Field k] (d : ℕ)
local notation "n" => coordinates d
local notation "S" => Spec (CommRingCat.of k)
local notation "Y" => ℙ(n; S)
local notation "π" => (Y ↘ S)

private theorem card_complement_coordinate (i : coordinates.{u} d) :
    Nat.card {j : coordinates.{u} d // j ≠ i} = d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = i), Fintype.card_ulift]
  simp

/-- The projective target is smooth of the asserted relative dimension. -/
theorem smoothOfRelativeDimension_projectiveTwistTarget : SmoothOfRelativeDimension d π := by
  refine smoothOfRelativeDimension_of_forall_exists_mem _ d fun y => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_standardOpen n S).ge (Set.mem_univ y))
  refine ⟨_, hi, ?_⟩
  rw [← standardOpenIso_hom_over]
  have h := AffineSpace.smoothOfRelativeDimension_over {j : n // j ≠ i} S
  have h' : SmoothOfRelativeDimension d (𝔸({j : n // j ≠ i}; S) ↘ S) := by
    rwa [card_complement_coordinate d i] at h
  simpa only [zero_add] using smoothOfRelativeDimension_comp 0 d
    (standardOpenIso n S i).hom _ (hg := h')

/-- Projective space with at least one coordinate over a field is integral. -/
theorem isIntegral_projectiveTwistTarget : IsIntegral Y := by
  have hspan : Ideal.span (Set.range (fun _ : n => (1 : Γ(S, ⊤)))) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨⟨0⟩, rfl⟩) isUnit_one
  let x : Y := homOfSections (𝟙 S) _ hspan (IsLocalRing.closedPoint k)
  let V (i : n) := standardOpen n S i
  have hx (i : n) : x ∈ V i := by
    change IsLocalRing.closedPoint k ∈ homOfSections (𝟙 S) _ hspan ⁻¹ᵁ V i
    rw [homOfSections_preimage_standardOpen, Scheme.basicOpen_of_isUnit _ isUnit_one]
    trivial
  have hconn (i : n) : _root_.IsPreconnected (V i : Set Y) := by
    let e := standardOpenIso n S i ≪≫ AffineSpace.SpecIso _ (.of k)
    have hr : Set.range (e.inv ≫ (V i).ι) = (V i : Set Y) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        show Set.range e.inv = Set.univ from Set.range_eq_univ.mpr e.inv.homeomorph.surjective,
        Set.image_univ, Scheme.Opens.range_ι]
    rw [← hr]
    exact (isConnected_range (e.inv ≫ _).continuous).isPreconnected
  have : ConnectedSpace Y := by
    refine connectedSpace_iff_univ.mpr ⟨⟨x, trivial⟩, ?_⟩
    have hs : (⋃ i, (V i : Set Y)) = Set.univ := by
      rw [← Opens.coe_iSup, iSup_standardOpen]
      rfl
    exact hs ▸ isPreconnected_iUnion ⟨x, Set.mem_iInter.mpr hx⟩ hconn
  have := smoothOfRelativeDimension_projectiveTwistTarget k d
  have := SmoothOfRelativeDimension.smooth d π
  have := IsRegular.of_smooth π
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  exact IsRegular.isIntegral _

/-- The topological dimension is one less than the number of homogeneous coordinates. -/
theorem topologicalKrullDim_projectiveTwistTarget : topologicalKrullDim Y = d := by
  have : IsIntegral Y := isIntegral_projectiveTwistTarget k d
  let A (i : coordinates.{u} d) := MvPolynomial {j : coordinates.{u} d // j ≠ i} k
  have h (i : coordinates.{u} d) : ringKrullDim (A i) = d := by
    change ringKrullDim (MvPolynomial {j : coordinates.{u} d // j ≠ i} k) = d
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, card_complement_coordinate d i]
  rw [← Scheme.dim_eq_topologicalKrullDim,
    Scheme.dim_eq_iSup_ringKrullDim_of_affineOpenCover Y (standardOpen n S)
      (iSup_standardOpen n S) (fun i => CommRingCat.of (A i))
      (fun i => standardOpenIso n S i ≪≫ AffineSpace.SpecIso _ (.of k))]
  simp [h]

/-- The target's own `𝒪(1)` is ample. -/
theorem isAmple_twist_one_projectiveTwistTarget : IsAmple π (twist n S 1) := by
  have h : IsVeryAmple π (twist n S 1) :=
    ⟨n, 𝟙 Y, inferInstance, inferInstance, Category.id_comp _, ⟨(pullbackId Y).app _⟩⟩
  exact ⟨h.isInvertible, 1, by decide, h.of_iso (ρ_ _).symm⟩

end

end Fpt.MilneConstant
