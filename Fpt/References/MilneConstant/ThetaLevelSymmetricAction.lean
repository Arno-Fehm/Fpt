import Fpt.References.MilneConstant.ArithmeticTatePower
import Fpt.References.MilneConstant.TatePolarizedSubgroupQuotient
import Fpt.References.MilneConstant.TateThetaGaloisFinite
import Fpt.References.MilneConstant.ThetaSymmetricSectionTransport
import Fpt.References.MilneConstant.ThetaSymmetricGaloisTransport

/-! The canonical geometric action on the symmetric power of a fixed ground bundle. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules
open TatePolarizedLattice AddCommGroup
open scoped TensorProduct

universe u
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable {A H : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [IsAbelianVariety A]
variable (i : H ⟶ A) [IsMonHom i]

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "p" => pullback.fst A.hom β
local notation "F" => Scheme.Modules.pullback p
local notation "iₖ" => (Over.pullback β).map i
local notation "J" => (kernelPointMap iₖ).range
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] T (Gp (K := K) A)

/-- The theta section over the geometric field can be taken on the pullback of
the actual ground-field tensor power. -/
theorem exists_geometric_thetaSection_of_levelImage (L : A.left.Modules) [L.IsInvertible]
    (symm : Nonempty (overPullback ι[A] L ≅ L)) (W : Submodule ℚ_[2] V) (n : ℕ)
    (himage : ∀ x : Gp (K := K) A,
      x ∈ levelImage W n ↔ ∃ z : GPoint (k := k) (K := K) ⟶ H, z ≫ i = x.toMul)
    (iso : ∀ x ∈ W, ∀ y ∈ W, groundThetaScalar (K := K) A L symm x y = 0) :
    ∃ s : J →* ThetaGroup J ((F).obj (L.tensorPow (2^n))),
      Function.RightInverse s (thetaProjection J ((F).obj (L.tensorPow (2^n)))) := by
  let M := (F).obj L
  have hsymm := nonempty_iso_inv_geometricBaseChange (K := K) A L symm
  have integral (x : T (Gp (K := K) A)) (hx : x ∈ integralLattice W)
      (y : T (Gp (K := K) A)) (hy : y ∈ integralLattice W) :
      geometricThetaPairing A M hsymm x y = 0 :=
    integral_pairing_eq_zero_of_scalar_isotropy (geometricThetaPairing A M hsymm)
      W iso hx hy
  obtain ⟨kill, isotropic⟩ :=
    exists_kernelRange_thetaIsotropic A M i W n himage hsymm integral
  obtain ⟨s, hs⟩ := thetaSection_of_isotropic J M (2^n) kill isotropic
  obtain ⟨e⟩ := nonempty_pullback_tensorPow_iso p L (2^n)
  let f : (Aₖ).left ⟶ (Aₖ).left := 𝟙 _
  let α := MulEquiv.refl J
  have hf (x : J) :
      (translateSection (α x).val).left ≫ f = f ≫ (translateSection x.val).left := by
    simp [α, f]
  let ef := (pullbackId (Aₖ).left).app (M.tensorPow (2^n)) ≪≫ e.symm
  exact ⟨thetaTransportSection J f α hf s hs ef, thetaTransportSection_rightInverse J f α hf s hs ef⟩

/-- The ground symmetrized power comes from the same fixed symmetric bundle
for all levels. -/
def symmetrisationTensorPowerIso (L : A.left.Modules) (m : ℕ) :
    (L.tensorPow m).symmetrisation ≅ L.symmetrisation.tensorPow m :=
  (Iso.refl (L.tensorPow m) ⊗ᵢ (nonempty_pullback_tensorPow_iso ι[A].left L m).some) ≪≫
    (L.tensorPowTensorObjIso (overPullback ι[A] L) m).symm

/-- The geometric comparison of the symmetric tensor power. -/
def geometricSymmetricTensorPowerIso (L : A.left.Modules) (m : ℕ) :
    (F).obj (L.symmetrisation.tensorPow m) ≅
      (F).obj (L.tensorPow m) ⊗ overPullback ι[Aₖ] ((F).obj (L.tensorPow m)) :=
  (F).mapIso (symmetrisationTensorPowerIso L m).symm ≪≫
    symmetricBundleBaseChangeIso (K := K) A (L.tensorPow m)

omit [CharP k 3] [CharP K 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem baseAut_inverse (σ : K ≃ₐ[k] K) :
    geometricBaseAut σ.symm ≫ geometricBaseAut σ = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (σ.symm : K →+* K)) ≫
    Spec.map (CommRingCat.ofHom (σ : K →+* K)) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact σ.symm_apply_apply x

omit [CharP k 3] [CharP K 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem sectionsGalois_inverse (σ : K ≃ₐ[k] K)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Aₖ) :
    geometricSectionsGalois A σ.symm (geometricSectionsGalois A σ x) = x := by
  let e := geometricSections (K := K) A
  change (e (pointAction A σ.symm (e.symm (e (pointAction A σ (e.symm (Additive.ofMul x))))))).toMul = x
  rw [e.symm_apply_apply]
  have h (y : Gp (K := K) A) : pointAction A σ.symm (pointAction A σ y) = y := by
    apply Additive.toMul.injective
    change geometricBaseAut σ.symm ≫ geometricBaseAut σ ≫ y.toMul = y.toMul
    rw [← Category.assoc, baseAut_inverse, Category.id_comp]
  rw [h]
  exact congrArg Additive.toMul (e.apply_symm_apply _)

omit [CharP K 3] in
private theorem sectionsGalois_mem_kernelRange (σ : K ≃ₐ[k] K) (x : J) :
    geometricSectionsGalois A σ x.val ∈ J := by
  let e := geometricSections (K := K) A
  let y := e.symm (Additive.ofMul x.val)
  have he : (e y).toMul = x.val := congrArg Additive.toMul (e.apply_symm_apply _)
  obtain ⟨z, hz⟩ := (geometricSections_mem_kernelRange_iff A i y).mp (he.symm ▸ x.property)
  change (e (pointAction A σ y)).toMul ∈ J
  apply (geometricSections_mem_kernelRange_iff A i _).mpr
  exact ⟨geometricBaseAut σ ≫ z, by
    change (geometricBaseAut σ ≫ z) ≫ i = geometricBaseAut σ ≫ y.toMul
    rw [Category.assoc, hz]⟩

/-- The Galois permutation on geometric sections restricts to the rational
points of the actual base-changed subgroup. -/
def geometricKernelGalois (σ : K ≃ₐ[k] K) : J ≃* J := by
  let act (τ : K ≃ₐ[k] K) : J →* J :=
    ((geometricSectionsGalois A τ).comp (J).subtype).codRestrict J
      (sectionsGalois_mem_kernelRange i τ)
  exact
    { act σ with
      invFun := act σ.symm
      left_inv := fun x => Subtype.ext (sectionsGalois_inverse (A := A) σ x.val)
      right_inv := fun x => Subtype.ext (by
        change geometricSectionsGalois A σ (geometricSectionsGalois A σ.symm x.val) = x.val
        simpa only [AlgEquiv.symm_symm] using sectionsGalois_inverse (A := A) σ.symm x.val) }

/-- Reindex a rational section of the base-changed subgroup by a Galois
automorphism of the scalar field. -/
def geometricKernelSectionsGalois (H : Over (Spec (.of k))) [GrpObj H]
    (σ : K ≃ₐ[k] K) (x : 𝟙_ (Over (Spec (.of K))) ⟶ geometricConstantBaseChange (K := K) H) :
    𝟙_ (Over (Spec (.of K))) ⟶ geometricConstantBaseChange (K := K) H :=
  let e := geometricSections (K := K) H
  (e (Additive.ofMul (geometricBaseAut σ ≫ (e.symm (Additive.ofMul x)).toMul))).toMul

/-- Reindexing the subgroup's rational sections agrees with reindexing
their images in the theta group. -/
theorem geometricKernelGalois_rangeRestrict (σ : K ≃ₐ[k] K)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ geometricConstantBaseChange (K := K) H) :
    geometricKernelGalois i σ ((kernelPointMap iₖ).rangeRestrict x) =
      (kernelPointMap iₖ).rangeRestrict (geometricKernelSectionsGalois H σ x) := by
  let e := geometricSections (K := K) H
  obtain ⟨y, he⟩ := e.surjective (Additive.ofMul x)
  have hx : (e y).toMul = x := congrArg Additive.toMul he
  subst x
  have hy : (geometricSections (K := K) A (onGeometricPoints (K := K) i y)).toMul =
      (e y).toMul ≫ iₖ := geometricSections_natural i y
  apply Subtype.ext
  change geometricSectionsGalois A σ ((e y).toMul ≫ iₖ) =
    geometricKernelSectionsGalois H σ (e y).toMul ≫ iₖ
  rw [← hy]
  let d := geometricSections (K := K) A
  change (d (pointAction A σ (d.symm (d (onGeometricPoints (K := K) i y))))).toMul =
    (e (Additive.ofMul (geometricBaseAut σ ≫ (e.symm (e y)).toMul))).toMul ≫ iₖ
  rw [d.symm_apply_apply, e.symm_apply_apply, ← geometricSections_natural i]
  apply congrArg (fun z => (d z).toMul)
  apply Additive.toMul.injective
  exact (Category.assoc (geometricBaseAut σ) y.toMul i).symm

/-- The semilinear scheme automorphism conjugates translations by the same
Galois permutation on the geometric kernel. -/
theorem geometricKernelGalois_translate (σ : K ≃ₐ[k] K) (x : J) :
    (translateSection (geometricKernelGalois i σ x).val).left ≫ geometricGaloisSchemeMap A σ =
      geometricGaloisSchemeMap A σ ≫ (translateSection x.val).left := by
  let e := geometricSections (K := K) A
  let y := e.symm (Additive.ofMul x.val)
  have he : (e y).toMul = x.val := congrArg Additive.toMul (e.apply_symm_apply _)
  change (translateSection (e (pointAction A σ y)).toMul).left ≫ geometricGaloisSchemeMap A σ =
    geometricGaloisSchemeMap A σ ≫ (translateSection x.val).left
  rw [← he]
  exact geometricGaloisSchemeMap_translate A σ y

/-- The canonical symmetrized kernel action is invariant for the actual
semilinear maps and the geometric Galois linearization. -/
theorem geometricThetaSymmetricSection_galois (L : A.left.Modules) [L.IsInvertible]
    (s : J →* ThetaGroup J ((F).obj L))
    (hs : Function.RightInverse s (thetaProjection J ((F).obj L))) (σ : K ≃ₐ[k] K) :
    let S := thetaSymmetricSection J ((F).obj L) s hs
    let hS := thetaSymmetricSection_rightInverse J ((F).obj L) s hs
    thetaTransportSection J (geometricGaloisSchemeMap A σ) (geometricKernelGalois i σ)
      (geometricKernelGalois_translate i σ) S hS (geometricGaloisSymmetricBundleIso A σ L) = S := by
  rw [geometricGaloisSymmetricBundleIso_eq_transport]
  exact thetaSymmetricSection_transport_eq J ((F).obj L)
    (geometricGaloisSchemeMap A σ) (geometricKernelGalois i σ)
    (geometricKernelGalois_translate i σ) s hs
    (geometricGaloisSchemeMap_inversion A σ).symm
    (geometricGaloisSchemeMap_lineBundleIso A σ L)

end
end Fpt.MilneConstant.TateGraph
