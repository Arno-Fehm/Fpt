import Fpt.References.MilneConstant.ThetaGaloisOverlap
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The two projections on each component of the finite Galois overlap. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u
noncomputable section

variable (k E : Type u) [Field k] [Field E] [Algebra k E]
  [FiniteDimensional k E] [IsGalois k E]

local notation "S" => Spec (CommRingCat.of E)
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k E))

/-- The double overlap of a finite Galois extension is a coproduct indexed
by its Galois group. Its first projection on each component is the identity. -/
def galoisScalarOverlapIso :
    (∐ fun _ : E ≃ₐ[k] E => S) ≅ pullback β β :=
  asIso (sigmaSpec fun _ : E ≃ₐ[k] E => CommRingCat.of E) ≪≫
    (Scheme.Spec.mapIso (galoisOverlapEquiv k E).toRingEquiv.toCommRingCatIso.op) ≪≫
    (pullbackSpecIso k E E).symm

private theorem galoisScalarOverlap_specMapIso_hom :
    (Scheme.Spec.mapIso (galoisOverlapEquiv k E).toRingEquiv.toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom (galoisOverlapEquiv k E).toRingEquiv.toRingHom) :=
  rfl

/-- The first coordinate of the Galois overlap has no scalar twist. -/
@[reassoc]
theorem galoisScalarOverlapIso_fst (σ : E ≃ₐ[k] E) :
    Sigma.ι (fun _ : E ≃ₐ[k] E => S) σ ≫ (galoisScalarOverlapIso k E).hom ≫
      pullback.fst β β = 𝟙 S := by
  simp only [galoisScalarOverlapIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    Category.assoc, ι_sigmaSpec_assoc, pullbackSpecIso_inv_fst, galoisScalarOverlap_specMapIso_hom]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  change galoisOverlapEquiv k E (a ⊗ₜ[k] (1 : E)) σ = a
  simp

/-- The second coordinate of a component is the corresponding semilinear
map on the field. -/
@[reassoc]
theorem galoisScalarOverlapIso_snd (σ : E ≃ₐ[k] E) :
    Sigma.ι (fun _ : E ≃ₐ[k] E => S) σ ≫ (galoisScalarOverlapIso k E).hom ≫
      pullback.snd β β = Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  simp only [galoisScalarOverlapIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    Category.assoc, ι_sigmaSpec_assoc, pullbackSpecIso_inv_snd, galoisScalarOverlap_specMapIso_hom]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  change galoisOverlapEquiv k E ((1 : E) ⊗ₜ[k] a) σ = σ a
  simp

/-- The Galois components are an open cover of the scalar double overlap. -/
def galoisScalarOverlapCover : (pullback β β).OpenCover :=
  (sigmaOpenCover (fun _ : E ≃ₐ[k] E => S)).pushforwardIso (galoisScalarOverlapIso k E).hom

@[simp]
theorem galoisScalarOverlapCover_f (σ : E ≃ₐ[k] E) :
    (galoisScalarOverlapCover k E).f σ =
      Sigma.ι (fun _ : E ≃ₐ[k] E => S) σ ≫ (galoisScalarOverlapIso k E).hom :=
  rfl

end
end Fpt.MilneConstant
