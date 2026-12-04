import Fpt.References.MilneConstant.ThetaSemilinearLift
import Fpt.References.MilneConstant.ThetaLevelSymmetricAction

/-! Transport of theta sections along isomorphisms, and the Galois permutation of the
translations by the kernel points. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000

section Iso

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
variable (J : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) {L M : A.left.Modules}

/-- The map of theta groups induced by an isomorphism of modules. -/
def thetaIsoHom (e : L ≅ M) : ThetaGroup J L →* ThetaGroup J M :=
  (((MonoidHom.fst J (Aut (moduleOverScheme L))).prod
    ((moduleIsoAut e).toMonoidHom.comp (MonoidHom.snd J (Aut (moduleOverScheme L))))).comp
      (thetaSubgroup J L).subtype).codRestrict (thetaSubgroup J M)
    fun a => (moduleIsoAut_inv_base e a.val.2).trans a.property

/-- Transport a theta section along an isomorphism of modules. -/
def thetaSectionOfIso (e : L ≅ M) (s : J →* ThetaGroup J L) : J →* ThetaGroup J M :=
  (thetaIsoHom J e).comp s

theorem thetaSectionOfIso_rightInverse (e : L ≅ M) (s : J →* ThetaGroup J L)
    (hs : Function.RightInverse s (thetaProjection J L)) :
    Function.RightInverse (thetaSectionOfIso J e s) (thetaProjection J M) :=
  fun x => hs x

/-- The isomorphism intertwines the lifts of the two sections. -/
theorem thetaSectionOfIso_comm (e : L ≅ M) (s : J →* ThetaGroup J L) (x : J) :
    (moduleAt A.left).map e.hom ≫ (thetaSectionOfIso J e s x).val.2.asIso.inv =
      (s x).val.2.asIso.inv ≫ (moduleAt A.left).map e.hom :=
  (moduleIsoAut_inverse_intertwines e (s x).val.2).symm

/-- Commutation with a semilinear map transfers along a semilinear isomorphism. -/
theorem thetaSectionOfIso_comm_semilinear (f : A.left ⟶ A.left) (α : J → J)
    (s : J →* ThetaGroup J L) (e : L ≅ M) (a : (Scheme.Modules.pullback f).obj L ≅ L)
    (d : (Scheme.Modules.pullback f).obj M ≅ M) (hc : (Scheme.Modules.pullback f).map e.hom ≫ d.hom = a.hom ≫ e.hom)
    (h : ∀ x, (s (α x)).val.2.asIso.inv ≫ semilinearLift f a =
      semilinearLift f a ≫ (s x).val.2.asIso.inv) (x : J) :
    (thetaSectionOfIso J e s (α x)).val.2.asIso.inv ≫ semilinearLift f d =
      semilinearLift f d ≫ (thetaSectionOfIso J e s x).val.2.asIso.inv := by
  let E := (moduleAt A.left).mapIso e
  apply (cancel_epi E.hom).mp
  have hl : semilinearLift f a ≫ E.hom = E.hom ≫ semilinearLift f d :=
    semilinearLift_comp f a d e hc
  have h₁ : E.hom ≫ (thetaSectionOfIso J e s (α x)).val.2.asIso.inv = (s (α x)).val.2.asIso.inv ≫ E.hom :=
    thetaSectionOfIso_comm J e s (α x)
  have h₂ : E.hom ≫ (thetaSectionOfIso J e s x).val.2.asIso.inv = (s x).val.2.asIso.inv ≫ E.hom :=
    thetaSectionOfIso_comm J e s x
  calc _ = (s (α x)).val.2.asIso.inv ≫ E.hom ≫ semilinearLift f d := by
        rw [← Category.assoc, h₁, Category.assoc]
    _ = semilinearLift f a ≫ (s x).val.2.asIso.inv ≫ E.hom := by
        rw [← hl, ← Category.assoc, h x, Category.assoc]
    _ = _ := by rw [← h₂, ← Category.assoc, hl, Category.assoc]

end Iso

section Points

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (H : Over (Spec (.of k))) [GrpObj H]

/-- The Galois action on the geometric sections of a group scheme. -/
def kernelPointGalois (σ : K ≃ₐ[k] K)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ geometricConstantBaseChange (K := K) H) :
    𝟙_ (Over (Spec (.of K))) ⟶ geometricConstantBaseChange (K := K) H :=
  (geometricSections (K := K) H (Additive.ofMul (geometricBaseAut σ ≫
    ((geometricSections (K := K) H).symm (Additive.ofMul x)).toMul))).toMul

theorem kernelPointGalois_apply (σ : K ≃ₐ[k] K) (y : Gp (K := K) H) :
    kernelPointGalois H σ (geometricSections (K := K) H y).toMul =
      (geometricSections (K := K) H (Additive.ofMul (geometricBaseAut σ ≫ y.toMul))).toMul := by
  have h : (geometricSections (K := K) H).symm
      (Additive.ofMul (geometricSections (K := K) H y).toMul) = y :=
    (geometricSections (K := K) H).symm_apply_apply y
  rw [kernelPointGalois, h]

private theorem baseAut_symm_comp (σ : K ≃ₐ[k] K) :
    geometricBaseAut σ ≫ geometricBaseAut σ.symm = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (σ : K →+* K)) ≫
    Spec.map (CommRingCat.ofHom (σ.symm : K →+* K)) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact σ.apply_symm_apply x

theorem kernelPointGalois_surjective (σ : K ≃ₐ[k] K) :
    Function.Surjective (kernelPointGalois H σ) := by
  intro x
  let e := geometricSections (K := K) H
  let y := e.symm (Additive.ofMul x)
  refine ⟨(e (Additive.ofMul (geometricBaseAut σ.symm ≫ y.toMul))).toMul, ?_⟩
  rw [kernelPointGalois_apply]
  change (e (Additive.ofMul (geometricBaseAut σ ≫ geometricBaseAut σ.symm ≫ y.toMul))).toMul = x
  rw [← Category.assoc, baseAut_symm_comp, Category.id_comp]
  exact congrArg Additive.toMul (e.apply_symm_apply _)

end Points

section Galois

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

/-- The permutations of the kernel points and of their images agree. -/
theorem geometricKernelGalois_point (σ : K ≃ₐ[k] K)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ geometricConstantBaseChange (K := K) H) :
    geometricKernelGalois i σ ((kernelPointMap iₖ).rangeRestrict x) =
      (kernelPointMap iₖ).rangeRestrict (kernelPointGalois H σ x) := by
  let e := geometricSections (K := K) H
  obtain ⟨y, he⟩ := e.surjective (Additive.ofMul x)
  have hx : (e y).toMul = x := congrArg Additive.toMul he
  subst x
  have hy : (geometricSections (K := K) A (onGeometricPoints (K := K) i y)).toMul =
      (e y).toMul ≫ iₖ := geometricSections_natural i y
  apply Subtype.ext
  change geometricSectionsGalois A σ ((e y).toMul ≫ iₖ) =
    kernelPointGalois H σ (e y).toMul ≫ iₖ
  rw [← hy, kernelPointGalois_apply]
  let d := geometricSections (K := K) A
  change (d (pointAction A σ (d.symm (d (onGeometricPoints (K := K) i y))))).toMul = _
  rw [d.symm_apply_apply, ← geometricSections_natural i]
  apply congrArg (fun z => (d z).toMul)
  apply Additive.toMul.injective
  change geometricBaseAut σ ≫ y.toMul ≫ i = (geometricBaseAut σ ≫ y.toMul) ≫ i
  rw [Category.assoc]

/-- The semilinear map permutes the translations by the kernel points. -/
theorem kernelPointTranslation_galois (σ : K ≃ₐ[k] K)
    (h : 𝟙_ (Over (Spec (.of K))) ⟶ geometricConstantBaseChange (K := K) H) :
    (kernelPointTranslation iₖ (kernelPointGalois H σ h)).left ≫ geometricGaloisSchemeMap A σ =
      geometricGaloisSchemeMap A σ ≫ (kernelPointTranslation iₖ h).left := by
  have t := geometricKernelGalois_translate i σ ((kernelPointMap iₖ).rangeRestrict h)
  rw [geometricKernelGalois_point] at t
  exact t

end Galois

end
end Fpt.MilneConstant.TateGraph
