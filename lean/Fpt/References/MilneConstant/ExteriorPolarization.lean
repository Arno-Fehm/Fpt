import WeilConjectures.AlgebraicGeometry.Modules.Ample
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Projective

/-! Projective polarizations of products over the ground field. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open Scheme.Modules
noncomputable section
universe u
variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)

private def pullbackSquareIso {D E : Scheme.{u}} {a : D ⟶ X} {b : D ⟶ E}
    {i : X ⟶ Y} {j : E ⟶ Y} (h : b ≫ j = a ≫ i) (T : Y.Modules) :
    (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback j).obj T) ≅
      (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback i).obj T) :=
  (pullbackComp b j).app T ≪≫ (pullbackCongr h).app T ≪≫ (pullbackComp a i).symm.app T

/-- Take the two projective embeddings over the base, followed by Segre. -/
theorem exterior_veryAmple (L : X.Modules) (M : Y.Modules)
    (hl : AlgebraicGeometry.IsVeryAmple p L) (hm : AlgebraicGeometry.IsVeryAmple q M) :
    AlgebraicGeometry.IsVeryAmple (Limits.pullback.fst p q ≫ p)
      ((Scheme.Modules.pullback (Limits.pullback.fst p q)).obj L ⊗
       (Scheme.Modules.pullback (Limits.pullback.snd p q)).obj M) := by
  obtain ⟨n,i,hn,hi,wi,⟨ei⟩⟩ := hl
  obtain ⟨m,j,hm',hj,wj,⟨ej⟩⟩ := hm
  let a := ℙ(n; S) ↘ S
  let b := ℙ(m; S) ↘ S
  let v := Limits.pullback.map p q a b i j (𝟙 S)
    ((Category.comp_id _).trans wi.symm) ((Category.comp_id _).trans wj.symm)
  have : MorphismProperty.IsStableUnderComposition (@IsClosedImmersion : MorphismProperty Scheme.{u}) := by
    constructor
    intro X' Y' Z' u v hu hv
    exact @IsClosedImmersion.comp X' Y' Z' u v hu hv
  have : IsClosedImmersion v := MorphismProperty.pullbackMap
    (P := @IsClosedImmersion) hi hj wi.symm wj.symm
  have h₁ : v ≫ Limits.pullback.fst a b = Limits.pullback.fst p q ≫ i := Limits.pullback.lift_fst _ _ _
  have h₂ : v ≫ Limits.pullback.snd a b = Limits.pullback.snd p q ≫ j := Limits.pullback.lift_snd _ _ _
  obtain ⟨s⟩ := ProjectiveSpace.nonempty_twistRestrict_segre_iso n m S
  obtain ⟨u⟩ := nonempty_pullback_tensorObj_iso v
    (ProjectiveSpace.twistRestrict (Limits.pullback.fst a b) 1)
    (ProjectiveSpace.twistRestrict (Limits.pullback.snd a b) 1)
  refine ⟨n × m, v ≫ ProjectiveSpace.segre n m S, inferInstance, inferInstance,
    ?_, ⟨(pullbackComp v _).symm.app _ ≪≫ (Scheme.Modules.pullback v).mapIso s ≪≫ u ≪≫
      ((pullbackSquareIso h₁ _ ≪≫ (Scheme.Modules.pullback _).mapIso ei) ⊗ᵢ
        (pullbackSquareIso h₂ _ ≪≫ (Scheme.Modules.pullback _).mapIso ej))⟩⟩
  rw [Category.assoc, ProjectiveSpace.segre_over, ← Category.assoc, h₁, Category.assoc, wi]

variable {k : Type u} [Field k]

/-- In the self-product the same exponent makes both factors very ample. -/
theorem exterior_square_ample (p : X ⟶ Spec (.of k)) (L : X.Modules)
    (h : AlgebraicGeometry.IsAmple p L) :
    AlgebraicGeometry.IsAmple (Limits.pullback.fst p p ≫ p)
      ((Scheme.Modules.pullback (Limits.pullback.fst p p)).obj L ⊗
       (Scheme.Modules.pullback (Limits.pullback.snd p p)).obj L) := by
  obtain ⟨hi,r,hr,hv⟩ := h
  let a := Limits.pullback.fst p p
  let b := Limits.pullback.snd p p
  refine ⟨inferInstance,r,hr,(exterior_veryAmple p p _ _ hv hv).of_iso ?_⟩
  exact ((nonempty_pullback_tensorPow_iso a L r).some ⊗ᵢ
        (nonempty_pullback_tensorPow_iso b L r).some) ≪≫
    (((Scheme.Modules.pullback a).obj L).tensorPowTensorObjIso ((Scheme.Modules.pullback b).obj L) r).symm
end
end Fpt.MilneConstant
