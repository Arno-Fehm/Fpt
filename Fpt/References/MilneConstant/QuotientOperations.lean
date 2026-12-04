import Fpt.References.MilneConstant.QuotientReverse
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Descent of the multiplication and inverse to the quotient of an
abelian variety by a finite flat subgroup scheme. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {S : Scheme.{u}} {A B C D : Over S}

theorem tensor_property (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (q : A ⟶ B) (r : C ⟶ D) (hq : P q.left) (hr : P r.left) :
    P (q ⊗ₘ r).left := by
  rw [Over.tensorHom_left]
  exact P.pullbackMap hq hr q.w.symm r.w.symm

theorem tensor_surjective (q : A ⟶ B) (r : C ⟶ D) [Surjective q.left] [Surjective r.left] :
    Surjective (q ⊗ₘ r).left := by
  have : MorphismProperty.IsStableUnderComposition (@Surjective.{u}) :=
    ⟨fun _ _ hf hg => ⟨hg.1.comp hf.1⟩⟩
  exact tensor_property (@Surjective.{u}) q r inferInstance inferInstance

/-- Descent of invariant morphisms through a faithfully flat cover in the
category of schemes over a fixed base. -/
theorem exists_over_desc (q : A ⟶ B) [EffectiveEpi q.left] (f : A ⟶ C)
    (consistent : ∀ {T : Over S} (x y : T ⟶ A), x ≫ q=y ≫ q → x ≫ f=y ≫ f) :
    ∃ g : B ⟶ C, q ≫ g=f := by
  let x := pullback.fst q.left q.left
  let y := pullback.snd q.left q.left
  have xy : x ≫ q.left=y ≫ q.left := pullback.condition
  let T := Over.mk (x ≫ A.hom)
  let a : T ⟶ A := Over.homMk x rfl
  let b : T ⟶ A := Over.homMk y (by
    change y ≫ A.hom=x ≫ A.hom
    rw [←q.w,←Category.assoc,←xy,Category.assoc])
  have hf : x ≫ f.left=y ≫ f.left := congrArg (fun w : T ⟶ C => w.left)
    (consistent a b (Over.OverMorphism.ext xy))
  obtain ⟨g,hg⟩ := IsRegularEpi.exists_of_isKernelPair q.left (IsPullback.of_hasPullback _ _) f.left hf
  exact ⟨Over.homMk g (by apply (cancel_epi q.left).mp; rw [←Category.assoc,hg,Over.w,Over.w]),
    Over.OverMorphism.ext hg⟩

variable {k : Type u} [Field k] {A H B : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj H]
variable (i : H ⟶ A) [IsMonHom i] (q : A ⟶ B) [IsFinite q.left] [Flat q.left] [Surjective q.left]
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
include ker

theorem quotient_inverse : ∃ j : B ⟶ B, q ≫ j=ι[A] ≫ q := by
  apply exists_over_desc
  intro T x y e
  have same := (quotient_point_eq i q T ker x y).mp e
  change x ≫ (ι[A] ≫ q)=y ≫ (ι[A] ≫ q)
  rw [←Category.assoc,←Category.assoc,←Hom.inv_def,←Hom.inv_def]
  exact (quotient_point_eq i q T ker _ _).mpr (by rw [map_inv,map_inv,same])

theorem quotient_multiplication : ∃ m : B ⊗ B ⟶ B, (q ⊗ₘ q) ≫ m=μ[A] ≫ q := by
  have : IsFinite (q ⊗ₘ q).left := tensor_property (@IsFinite) q q inferInstance inferInstance
  have : Flat (q ⊗ₘ q).left := tensor_property (@Flat) q q inferInstance inferInstance
  have : Surjective (q ⊗ₘ q).left := tensor_surjective q q
  apply exists_over_desc
  intro T x y e
  have e₁ : (x ≫ fst A A) ≫ q=(y ≫ fst A A) ≫ q := by
    simpa using congrArg (· ≫ fst B B) e
  have e₂ : (x ≫ snd A A) ≫ q=(y ≫ snd A A) ≫ q := by
    simpa using congrArg (· ≫ snd B B) e
  have s₁ := (quotient_point_eq i q T ker _ _).mp e₁
  have s₂ := (quotient_point_eq i q T ker _ _).mp e₂
  rw [←Category.assoc,←Category.assoc]
  apply (quotient_point_eq i q T ker _ _).mpr
  have expand (w : T ⟶ A ⊗ A) : w ≫ μ[A]=(w ≫ fst A A)*(w ≫ snd A A) := by
    rw [Hom.mul_def,lift_comp_fst_snd]
  rw [expand x,expand y,map_mul,map_mul,s₁,s₂]

end
end Fpt.MilneConstant.TateGraph
