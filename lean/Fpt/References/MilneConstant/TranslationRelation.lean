import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! The free translation relation of a subgroup scheme, expressed
functorially so it applies to all schemes of test points. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
universe v u
noncomputable section
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {H A : C} [GrpObj H] [GrpObj A]

/-- `(h,a) ↦ a i(h)` for a subgroup homomorphism `i:H→A`. -/
def translateBy (i : H ⟶ A) : H ⊗ A ⟶ A := snd H A * (fst H A ≫ i)

theorem comp_translateBy (i : H ⟶ A) {T : C} (z : T ⟶ H ⊗ A) :
    z ≫ translateBy i = (z ≫ snd H A)*((z ≫ fst H A) ≫ i) := by
  rw [translateBy,MonObj.comp_mul,Category.assoc]

/-- Translation is the projection after an isomorphism even when `H`
is not a constant group scheme. -/
def translationShear (i : H ⟶ A) : H ⊗ A ≅ H ⊗ A where
  hom := lift (fst H A) (translateBy i)
  inv := lift (fst H A) (snd H A * (fst H A ≫ i)⁻¹)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [translateBy,MonObj.comp_mul,GrpObj.comp_inv]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [translateBy,MonObj.comp_mul]

theorem translateBy_eq (i : H ⟶ A) : translateBy i = (translationShear i).hom ≫ snd H A :=
  (lift_snd _ _).symm

theorem translationRelation_mono (i : H ⟶ A) [Mono i] {T : C}
    (z w : T ⟶ H ⊗ A) (h : z ≫ snd H A=w ≫ snd H A)
    (h' : z ≫ translateBy i=w ≫ translateBy i) : z=w := by
  rw [comp_translateBy,comp_translateBy,h] at h'
  exact CartesianMonoidalCategory.hom_ext z w ((cancel_mono i).mp (mul_left_cancel h')) h

theorem translationRelation_equivalence (i : H ⟶ A) [IsMonHom i] (T : C) :
    Equivalence fun x y : T ⟶ A => ∃ a : T ⟶ H ⊗ A, a ≫ snd H A=x ∧ a ≫ translateBy i=y := by
  have iff (x y : T ⟶ A) :
      (∃ a : T ⟶ H ⊗ A, a ≫ snd H A=x ∧ a ≫ translateBy i=y) ↔
      ∃ h : T ⟶ H, x*(h ≫ i)=y := by
    constructor
    · rintro ⟨a,rfl,rfl⟩; exact ⟨a ≫ fst H A,(comp_translateBy i a).symm⟩
    · rintro ⟨h,hh⟩; exact ⟨lift h x,lift_snd _ _,by simpa only [comp_translateBy,lift_fst,lift_snd] using hh⟩
  refine ⟨fun x => (iff x x).mpr ⟨1,by simp⟩,?_,?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := (iff x y).mp h
    exact (iff _ _).mpr ⟨a⁻¹,by rw [GrpObj.inv_comp,mul_inv_cancel_right]⟩
  · intro x y z h h'
    obtain ⟨a,rfl⟩ := (iff x y).mp h
    obtain ⟨b,rfl⟩ := (iff _ z).mp h'
    exact (iff _ _).mpr ⟨a*b,by rw [MonObj.mul_comp,_root_.mul_assoc]⟩

end
end Fpt.MilneConstant.TateGraph
