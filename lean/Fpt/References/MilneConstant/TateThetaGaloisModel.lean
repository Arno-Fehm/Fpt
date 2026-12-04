import Fpt.References.MilneConstant.TateThetaGeometricPoints
import Fpt.References.MilneConstant.TateTorsionTranslation

/-! Geometric Galois maps and their compatibility with translations and pullback. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A]
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "p" => pullback.fst A.hom β
local notation "q" => pullback.snd A.hom β

/-- The semilinear map on the base-changed scheme induced by a Galois automorphism. -/
def geometricGaloisSchemeMap (σ : K ≃ₐ[k] K) : (Aₖ).left ⟶ (Aₖ).left :=
  pullback.map A.hom β A.hom β (𝟙 A.left) (geometricBaseAut σ).left (𝟙 _)
    (by simp) (by rw [Category.comp_id]; exact (geometricBaseAut σ).w.symm)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] [GrpObj A] in
@[reassoc (attr := simp)]
theorem geometricGaloisSchemeMap_fst (σ : K ≃ₐ[k] K) : geometricGaloisSchemeMap A σ ≫ p = p := by
  simp [geometricGaloisSchemeMap, pullback.map]

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] [GrpObj A] in
@[reassoc (attr := simp)]
theorem geometricGaloisSchemeMap_snd (σ : K ≃ₐ[k] K) :
    geometricGaloisSchemeMap A σ ≫ q = q ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K)) := by
  simp [geometricGaloisSchemeMap, pullback.map, geometricBaseAut]

private abbrev sourceOverGround : Over (Spec (.of k)) := (Over.map β).obj Aₖ

private def projectToGround : sourceOverGround (K := K) A ⟶ A :=
  Over.homMk p pullback.condition

private def projectToField : sourceOverGround (K := K) A ⟶ GPoint (k := k) (K := K) :=
  Over.homMk q rfl

private def galoisOverGround (σ : K ≃ₐ[k] K) :
    sourceOverGround (K := K) A ⟶ sourceOverGround (K := K) A :=
  Over.homMk (geometricGaloisSchemeMap A σ) (by
    change geometricGaloisSchemeMap A σ ≫ q ≫ β = q ≫ β
    rw [← Category.assoc, geometricGaloisSchemeMap_snd, Category.assoc]
    exact congrArg (q ≫ ·) (geometricBaseAut σ).w)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] [GrpObj A] in
private theorem galoisOverGround_projectToGround (σ : K ≃ₐ[k] K) :
    galoisOverGround A σ ≫ projectToGround (K := K) A = projectToGround (K := K) A :=
  Over.OverMorphism.ext (geometricGaloisSchemeMap_fst A σ)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] [GrpObj A] in
private theorem galoisOverGround_projectToField (σ : K ≃ₐ[k] K) :
    galoisOverGround A σ ≫ projectToField (K := K) A =
      projectToField (K := K) A ≫ geometricBaseAut σ :=
  Over.OverMorphism.ext (geometricGaloisSchemeMap_snd A σ)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem adj_apply_mul {X : Over (Spec (.of K))}
    (x y : (Over.map β).obj X ⟶ A) :
    (Over.mapPullbackAdj β).homEquiv X A (x*y) =
      (Over.mapPullbackAdj β).homEquiv X A x * (Over.mapPullbackAdj β).homEquiv X A y := by
  simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] [GrpObj A] in
private theorem projectToGround_adjoint :
    (Over.mapPullbackAdj β).homEquiv Aₖ A (projectToGround (K := K) A) = 𝟙 Aₖ := by
  apply ((Over.mapPullbackAdj β).homEquiv Aₖ A).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, (Over.map β).map_id Aₖ, Category.id_comp]
  rfl

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem geometricSections_adjoint (x : Gp (K := K) A) :
    (Over.mapPullbackAdj β).homEquiv Aₖ A (projectToField (K := K) A ≫ x.toMul) =
      toUnit Aₖ ≫ (geometricSections (K := K) A x).toMul := by
  apply ((Over.mapPullbackAdj β).homEquiv Aₖ A).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  apply Over.OverMorphism.ext
  change q ≫ x.toMul.left = (q ≫ (geometricSections (K := K) A x).toMul.left) ≫ p
  rw [Category.assoc, geometricSections_left_fst]

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem translateSection_projectToGround (x : Gp (K := K) A) :
    (translateSection (geometricSections (K := K) A x).toMul).left ≫ p =
      (projectToGround (K := K) A * (projectToField (K := K) A ≫ x.toMul)).left := by
  let e := (Over.mapPullbackAdj β).homEquiv Aₖ A
  have h : e (projectToGround (K := K) A * (projectToField (K := K) A ≫ x.toMul)) =
      translateSection (geometricSections (K := K) A x).toMul := by
    change (Over.mapPullbackAdj β).homEquiv Aₖ A _ = _
    rw [adj_apply_mul, projectToGround_adjoint, geometricSections_adjoint, translateSection]
  exact congrArg Over.Hom.left ((e.symm_apply_eq).2 h.symm)

/-- Galois acts on translations through its action on the geometric point. -/
theorem geometricGaloisSchemeMap_translate (σ : K ≃ₐ[k] K) (x : Gp (K := K) A) :
    (translateSection (geometricSections (K := K) A
      (Additive.ofMul (geometricBaseAut σ ≫ x.toMul))).toMul).left ≫
        geometricGaloisSchemeMap A σ =
      geometricGaloisSchemeMap A σ ≫ (translateSection
        (geometricSections (K := K) A x).toMul).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, geometricGaloisSchemeMap_fst, translateSection_projectToGround,
      Category.assoc, translateSection_projectToGround]
    change (projectToGround (K := K) A *
        (projectToField (K := K) A ≫ geometricBaseAut σ ≫ x.toMul)).left =
      (galoisOverGround A σ ≫
        (projectToGround (K := K) A * (projectToField (K := K) A ≫ x.toMul))).left
    rw [MonObj.comp_mul, galoisOverGround_projectToGround,
      ← Category.assoc (galoisOverGround A σ) (projectToField (K := K) A) x.toMul,
      galoisOverGround_projectToField, Category.assoc]
  · let t₁ := translateSection (geometricSections (K := K) A
      (Additive.ofMul (geometricBaseAut σ ≫ x.toMul))).toMul
    let t₂ := translateSection (geometricSections (K := K) A x).toMul
    have h₁ : t₁.left ≫ q = q := t₁.w
    have h₂ : t₂.left ≫ q = q := t₂.w
    change (t₁.left ≫ geometricGaloisSchemeMap A σ) ≫ q =
      (geometricGaloisSchemeMap A σ ≫ t₂.left) ≫ q
    rw [Category.assoc, Category.assoc, h₂, geometricGaloisSchemeMap_snd, ← Category.assoc, h₁]

/-- The pullback to the geometric field of a line bundle from the ground field is
preserved by the semilinear Galois maps. -/
def geometricGaloisSchemeMap_lineBundleIso (σ : K ≃ₐ[k] K) (M : A.left.Modules) :
    (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).obj
      ((Scheme.Modules.pullback p).obj M) ≅ (Scheme.Modules.pullback p).obj M :=
  (pullbackComp _ _).app M ≪≫ (pullbackCongr (geometricGaloisSchemeMap_fst A σ)).app M

end
end Fpt.MilneConstant.TateGraph
