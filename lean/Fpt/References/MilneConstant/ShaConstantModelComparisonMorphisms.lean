/-
The verification of the inverse system's affine transition maps follows
WeilConjectures/SixFunctors/Etale/BaseChangeTheorems/SeparablyClosed.lean.
Copyright (c) 2026 Claude. Released under Apache 2.0.
-/
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.SeparablyClosed
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! A finite family of morphisms from a scalar-extended arithmetic scheme
descends to one finite field extension. We use the Weil library's inverse
limit of base changes and retain the original global morphisms. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K : Type} [Field k] [Field K] [Algebra k K] {C : Scheme.{0}}
  (p : C ⟶ Spec (.of k)) [QuasiCompact p] [QuasiSeparated p]
local notation "c" => baseChangeAdjoinFinsetCone K p
local notation "G" => baseChangeAdjoinFinsetDiagram K p

private theorem morphisms_over_finset {ι : Type} [Finite ι] {X : ι → Scheme.{0}}
    (f : ∀ i, X i ⟶ Spec (.of k)) [∀ i, LocallyOfFinitePresentation (f i)]
    (g : ∀ i, (c).pt ⟶ X i)
    (h : ∀ i, g i ≫ f i = pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫ p) :
    ∃ (s : Finset K) (φ : ∀ i, (G).obj (op s) ⟶ X i),
      (∀ i, φ i ≫ f i = (baseChangeAdjoinFinsetπ K p).app (op s) ≫ p) ∧
      ∀ i, (c).π.app (op s) ≫ φ i = g i := by
  have (j : (Finset K)ᵒᵖ) : CompactSpace ((G).obj j) :=
    inferInstanceAs (CompactSpace ↥(pullback p _))
  have (j : (Finset K)ᵒᵖ) : QuasiSeparatedSpace ((G).obj j) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd p
      (Spec.map (CommRingCat.ofHom (algebraMap k (Algebra.adjoin k (j.unop : Set K))))))
  have : ∀ {i j : (Finset K)ᵒᵖ} (u : i ⟶ j), IsAffineHom ((G).map u) := fun {i j} u => by
    let b := Spec.map (CommRingCat.ofHom (algebraMap k (Algebra.adjoin k (j.unop : Set K))))
    have : IsAffineHom (pullback.fst p b) :=
      MorphismProperty.pullback_fst (P:=@IsAffineHom) _ _ inferInstance
    have : IsAffineHom ((G).map u ≫ pullback.fst p b) := by
      simp only [baseChangeAdjoinFinsetDiagram,pullback.lift_fst,Category.comp_id,b]
      exact MorphismProperty.pullback_fst (P:=@IsAffineHom) _ _ inferInstance
    exact IsAffineHom.of_comp _ (pullback.fst p b)
  let t := baseChangeAdjoinFinsetπ K p ≫ (Functor.const _).map p
  have compat (i : ι) : (c).π ≫ t = (Functor.const _).map (g i ≫ f i) := by
    ext j
    change ((c).π.app j) ≫ ((baseChangeAdjoinFinsetπ K p).app j ≫ p) = g i ≫ f i
    rw [← Category.assoc,← baseChangeAdjoinFinset_fst_eq,h]
  choose j ψ recovers structureMap using fun i =>
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation G t (f i) c
      (isLimitBaseChangeAdjoinFinsetCone K p) (g i) (compat i)
  obtain ⟨s,hs⟩ := Finite.exists_le (fun i => (j i).unop)
  let u (i : ι) : op s ⟶ j i := (homOfLE (hs i)).op
  refine ⟨s,fun i => (G).map (u i) ≫ ψ i,?_,?_⟩
  · intro i
    rw [Category.assoc,structureMap]
    exact t.naturality (u i) |>.trans (Category.comp_id _)
  · intro i
    rw [← Category.assoc,(c).w (u i),recovers]

variable (K) in
/-- Projection from the scalar extension to a finite field of definition. -/
def geometricStageProjection (L : IntermediateField k K) :
    pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
      pullback p (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
  pullback.map _ _ _ _ (𝟙 C) (Spec.map (CommRingCat.ofHom L.val.toRingHom)) (𝟙 _)
    (by simp) (by simp only [Category.comp_id]; rw [← Spec.map_comp]; rfl)

/-- Every chosen morphism in the family is the scalar extension of an
actual morphism over one finite intermediate field. -/
theorem exists_morphisms_commonFiniteField [Algebra.IsAlgebraic k K]
    {ι : Type} [Finite ι] {X : ι → Scheme.{0}}
    (f : ∀ i, X i ⟶ Spec (.of k)) [∀ i, LocallyOfFinitePresentation (f i)]
    (g : ∀ i, pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ X i)
    (overBase : ∀ i, g i ≫ f i = pullback.fst p _ ≫ p) :
    ∃ L : IntermediateField k K, Module.Finite k L ∧
      ∃ (q : ∀ i, pullback p (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ X i),
        (∀ i, q i ≫ f i = pullback.fst p _ ≫ p) ∧
        ∀ i, geometricStageProjection K p L ≫ q i = g i := by
  obtain ⟨s,φ,overStage,hφ⟩ := morphisms_over_finset p f g overBase
  let A := Algebra.adjoin k (s : Set K)
  let L : IntermediateField k K := (Algebra.IsAlgebraic.toIntermediateField A)
  have finite : Module.Finite k A :=
    Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet
      (fun x _ => Algebra.IsIntegral.isIntegral (R:=k) x)
  exact ⟨L,finite,φ,overStage,hφ⟩

end
end Fpt.MilneConstant.ShaTate
