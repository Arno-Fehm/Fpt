import Mathlib.FieldTheory.Galois.Infinite

/-! Realizing a finite permutation image of a Krull Galois group on an actual
finite Galois extension, with its restriction map. This applies also to the
affine action associated with a continuous crossed homomorphism. -/
namespace Fpt.Kummer
noncomputable section
open IntermediateField

theorem open_galois_image {K L D : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [Group D] (f : (L ≃ₐ[K] L) →* D) (ho : IsOpen (f.ker : Set (L ≃ₐ[K] L))) :
    ∃ M : IntermediateField K L, ∃ _ : FiniteDimensional K M, ∃ _ : IsGalois K M,
      ∃ e : f.range ≃* (M ≃ₐ[K] M),
        ∀ g : L ≃ₐ[K] L, e (f.rangeRestrict g) = g.restrictNormal M := by
  let H : ClosedSubgroup (L ≃ₐ[K] L) := ⟨f.ker,f.ker.isClosed_of_isOpen ho⟩
  let M := IntermediateField.fixedField H.toSubgroup
  have he : M.fixingSubgroup=H.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField H
  letI : H.Normal := f.normal_ker
  have hn : M.fixingSubgroup.Normal := he ▸ inferInstanceAs H.Normal
  letI : IsGalois K M := (InfiniteGalois.normal_iff_isGalois M).mp hn
  letI : FiniteDimensional K M := (InfiniteGalois.isOpen_iff_finite M).mp (by
    change IsOpen (M.fixingSubgroup : Set (L ≃ₐ[K] L))
    simpa only [he] using ho)
  let e := (QuotientGroup.quotientKerEquivRange f).symm.trans (InfiniteGalois.normalAutEquivQuotient H)
  refine ⟨M,inferInstance,inferInstance,e,?_⟩
  intro g
  change InfiniteGalois.normalAutEquivQuotient H ((QuotientGroup.quotientKerEquivRange f).symm (f.rangeRestrict g)) = _
  have eq : (QuotientGroup.quotientKerEquivRange f).symm (f.rangeRestrict g) = QuotientGroup.mk g :=
    (QuotientGroup.quotientKerEquivRange f).symm_apply_eq.mpr rfl
  rw [eq]
  rfl

end
end Fpt.Kummer
