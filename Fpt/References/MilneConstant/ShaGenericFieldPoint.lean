import Fpt.References.MilneConstant.ConstantMapsCurve
import Fpt.References.MilneConstant.ShaKummerHilbert
import WeilConjectures.Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Descent of a geometric generic point fixed by its absolute Galois group. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S] [IsGalois K S]

/-- Every fixed-valued ring map to a Galois extension takes its values in
the ground field, compatibly with the original ring map. -/
theorem descend_fixed_ring_map {R : Type u} [CommRing R] (f : R →+* S)
    (fixed : ∀ (σ : Gal(S/K)) r, σ (f r) = f r) :
    ∃ b : R →+* K, (algebraMap K S).comp b = f := by
  have hv (r : R) : ∃ t : K, algebraMap K S t = f r :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 (fun σ => fixed σ r)
  choose v h using hv
  let b : R →+* K :=
    { toFun := v
      map_one' := (algebraMap K S).injective (by rw [h, map_one, map_one])
      map_zero' := (algebraMap K S).injective (by rw [h, map_zero, map_zero])
      map_add' x y := (algebraMap K S).injective (by rw [h, map_add, map_add, h, h])
      map_mul' x y := (algebraMap K S).injective (by rw [h, map_mul, map_mul, h, h]) }
  exact ⟨b, RingHom.ext h⟩

/-- Galois-fixed geometric points descend to rational points of an arbitrary
scheme. The argument works at the residue field of the actual image point. -/
theorem descend_fixed_scheme_point {X : Scheme.{u}} (p : Spec (.of S) ⟶ X)
    (fixed : ∀ σ : Gal(S/K), Spec.map (CommRingCat.ofHom (σ:S →+* S)) ≫ p = p) :
    ∃ b : Spec (.of K) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap K S)) ≫ b = p := by
  let x := p (IsLocalRing.closedPoint S)
  obtain ⟨f,hf⟩ := Scheme.exists_eq_spec_map_comp_fromSpecResidueField p x rfl
  have h (σ : Gal(S/K)) : f ≫ CommRingCat.ofHom (σ:S →+* S) = f := by
    rw [← Spec.map_inj, Spec.map_comp, ← cancel_mono (X.fromSpecResidueField x), Category.assoc, ← hf]
    exact fixed σ
  obtain ⟨b,hb⟩ := descend_fixed_ring_map f.hom (fun σ r => ConcreteCategory.congr_hom (h σ) r)
  refine ⟨Spec.map (CommRingCat.ofHom b) ≫ X.fromSpecResidueField x, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp, hf]
  exact congrArg (fun a : X.residueField x ⟶ CommRingCat.of S => Spec.map a ≫ _) (CommRingCat.hom_ext hb)

omit [IsGalois K S] in
theorem field_extension_spec_epi : Epi (Spec.map (CommRingCat.ofHom (algebraMap K S))) := by
  have h : (algebraMap K S).FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  obtain ⟨_,_⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K S))).2 h
  exact Flat.epi_of_flat_of_surjective _

end
end Fpt.MilneConstant.ShaTate
