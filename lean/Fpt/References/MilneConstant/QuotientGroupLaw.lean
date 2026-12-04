import Fpt.References.MilneConstant.QuotientOperations

/-! The quotient of an abelian variety by a finite flat subgroup is a
group scheme. The group identities descend along the cover and its products. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe v u
noncomputable section
section Cartesian
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {A B : C} [GrpObj A] (q : A ⟶ B) [Epi q] [Epi ((q ⊗ₘ q) ⊗ₘ q)]
variable (m : B ⊗ B ⟶ B) (j : B ⟶ B) (hm : (q ⊗ₘ q) ≫ m=μ[A] ≫ q) (hj : q ≫ j=ι[A] ≫ q)
include hm hj

/-- Group laws descend once the individual operations do. -/
theorem group_law_of_operations : ∃ h : GrpObj B, @IsMonHom C _ _ A B _ h.toMonObj q := by
  have mulLift {T : C} (x y : T ⟶ A) : lift (x ≫ q) (y ≫ q) ≫ m=(x*y) ≫ q := by
    rw [←lift_map,Category.assoc,hm,Hom.mul_def,Category.assoc]
  have hleft : lift (toUnit A) q=q ≫ (λ_ B).inv := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hright : lift q (toUnit A)=q ≫ (ρ_ B).inv := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have oneQ : toUnit A ≫ η[A] ≫ q=(1 : A ⟶ A) ≫ q := by rw [Hom.one_def,Category.assoc]
  have invQ : q ≫ j=(𝟙 A)⁻¹ ≫ q := by simpa [Hom.inv_def] using hj
  let x := fst (A ⊗ A) A ≫ fst A A
  let y := fst (A ⊗ A) A ≫ snd A A
  let z := snd (A ⊗ A) A
  have triple : (q ⊗ₘ q) ⊗ₘ q=lift (lift (x ≫ q) (y ≫ q)) (z ≫ q) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [x,y]
    · simp [z]
  let h : GrpObj B := {
    one := η[A] ≫ q
    mul := m
    inv := j
    one_mul := by
      apply (cancel_epi (q ≫ (λ_ B).inv)).mp
      rw [←hleft,lift_whiskerRight_assoc,lift_leftUnitor_hom,oneQ]
      simpa only [Category.id_comp,_root_.one_mul] using mulLift (1 : A ⟶ A) (𝟙 A)
    mul_one := by
      apply (cancel_epi (q ≫ (ρ_ B).inv)).mp
      rw [←hright,lift_whiskerLeft_assoc,lift_rightUnitor_hom,oneQ]
      simpa only [Category.id_comp,_root_.mul_one] using mulLift (𝟙 A) (1 : A ⟶ A)
    mul_assoc := by
      apply (cancel_epi ((q ⊗ₘ q) ⊗ₘ q)).mp
      rw [triple,lift_whiskerRight_assoc,lift_lift_associator_hom_assoc,lift_whiskerLeft_assoc,
        mulLift,mulLift,mulLift,mulLift,_root_.mul_assoc]
    left_inv := by
      apply (cancel_epi q).mp
      rw [comp_lift_assoc,Category.comp_id,invQ]
      have h := mulLift (𝟙 A)⁻¹ (𝟙 A)
      simpa only [Category.id_comp,inv_mul_cancel,Category.assoc,comp_toUnit_assoc,Hom.one_def] using h
    right_inv := by
      apply (cancel_epi q).mp
      rw [comp_lift_assoc,Category.comp_id,invQ]
      have h := mulLift (𝟙 A) (𝟙 A)⁻¹
      simpa only [Category.id_comp,mul_inv_cancel,Category.assoc,comp_toUnit_assoc,Hom.one_def] using h }
  exact ⟨h,⟨rfl,hm.symm⟩⟩

end Cartesian
variable {k : Type u} [Field k] {A H B : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj H]
variable (i : H ⟶ A) [IsMonHom i] (q : A ⟶ B) [IsFinite q.left] [Flat q.left] [Surjective q.left]

theorem scheme_quotient_group_law
    (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left) :
    ∃ h : GrpObj B, @IsMonHom _ _ _ A B _ h.toMonObj q := by
  have : Flat (q ⊗ₘ q).left := tensor_property (@Flat) q q inferInstance inferInstance
  have : Surjective (q ⊗ₘ q).left := tensor_surjective q q
  have : Flat ((q ⊗ₘ q) ⊗ₘ q).left := tensor_property (@Flat) _ q inferInstance inferInstance
  have : Surjective ((q ⊗ₘ q) ⊗ₘ q).left := tensor_surjective _ q
  have : Epi ((q ⊗ₘ q) ⊗ₘ q).left := Flat.epi_of_flat_of_surjective _
  have : Epi ((q ⊗ₘ q) ⊗ₘ q) := Over.epi_of_epi_left _
  have : Epi q := Over.epi_of_epi_left q
  obtain ⟨m,hm⟩ := quotient_multiplication i q ker
  obtain ⟨j,hj⟩ := quotient_inverse i q ker
  exact group_law_of_operations q m j hm hj

end
end Fpt.MilneConstant.TateGraph
