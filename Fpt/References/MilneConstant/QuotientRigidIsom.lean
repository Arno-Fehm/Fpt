import Fpt.References.MilneConstant.QuotientRigidity

/-! Every scheme isomorphism between abelian varieties may be translated
to a group isomorphism over the same ground field. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] {A B : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]

/-- Every morphism of abelian varieties preserving the origin is a
homomorphism. The target may be any separated group scheme. -/
theorem isMonHom_of_pointed (f : A ⟶ B) (pointed : η[A] ≫ f=η[B]) : IsMonHom f := by
  have sends_one : (1 : A ⟶ A) ≫ f=1 := by rw [Hom.one_def,Category.assoc,pointed,←Hom.one_def]
  let d := (μ[A] ≫ f) / ((f ⊗ₘ f) ≫ μ[B])
  have deq (x y : A ⟶ A) : lift x y ≫ d=((x*y) ≫ f)/((x ≫ f)*(y ≫ f)) := by
    dsimp only [d]
    rw [GrpObj.comp_div,lift_map_assoc,Hom.mul_def,Hom.mul_def,Category.assoc]
  have hd : d=1 := rigid_axes d
    (by rw [deq,_root_.mul_one,sends_one,_root_.mul_one,div_self'])
    (by rw [deq,_root_.one_mul,sends_one,_root_.one_mul,div_self'])
  exact ⟨pointed,div_eq_one.mp hd⟩

/-- Forgetting the origin and group law does not identify previously
nonisomorphic abelian varieties over a field. -/
theorem group_iso_from_scheme_iso (e : A ≅ B) : ∃ t : A ≅ B, IsMonHom t.hom := by
  let p := η[A] ≫ e.hom
  let t := e.trans (AlgebraicGeometry.GrpObj.mulRightIso B p⁻¹)
  refine ⟨t,isMonHom_of_pointed t.hom ?_⟩
  change η[A] ≫ e.hom ≫ AlgebraicGeometry.GrpObj.mulRight B p⁻¹=η[B]
  rw [←Category.assoc,AlgebraicGeometry.GrpObj.comp_mulRight_eq_mul,toUnit_unit,Category.id_comp]
  change p * p⁻¹=η[B]
  rw [mul_inv_cancel,Hom.one_def,toUnit_unit,Category.id_comp]

end
end Fpt.MilneConstant.TateGraph
