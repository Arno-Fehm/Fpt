import Fpt.References.MilneConstant.TateThetaGeometricUnit
import Fpt.References.MilneConstant.ThetaTranslationGluing
import Fpt.References.MilneConstant.TatePolarizedQuotient
import Fpt.References.MilneConstant.GeometricTateReduction

/-! Over an algebraically closed ground field, every rational Tate subspace
defines quotient isogenies. Identify their translation subgroups on rational sections. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
open TatePolarizedLattice
open scoped TensorProduct
universe u
noncomputable section
set_option quotPrecheck false
variable {k : Type u} [Field k] [CharP k 3] [IsAlgClosed k]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "G" => Gp (K := k) A
local notation "V" => Q ⊗[R] T G

private def pointSourceEquiv {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y Z : C} [GrpObj Z] (e : X ≅ Y) : Additive (Y ⟶ Z) ≃+ Additive (X ⟶ Z) where
  toFun x := Additive.ofMul (e.hom ≫ x.toMul)
  invFun x := Additive.ofMul (e.inv ≫ x.toMul)
  left_inv x := congrArg Additive.ofMul (e.inv_hom_id_assoc x.toMul)
  right_inv x := congrArg Additive.ofMul (e.hom_inv_id_assoc x.toMul)
  map_add' x y := congrArg Additive.ofMul (MonObj.comp_mul e.hom x.toMul y.toMul)

/-- In the self extension this changes the source of the points without
changing the ambient group scheme. -/
def geometricSelfSections : G ≃+ Additive (𝟙_ (Over (Spec (.of k))) ⟶ A) :=
  pointSourceEquiv (geometricUnitIso k)

theorem stable_over_geometric_field (W : Submodule Q V) (σ : k ≃ₐ[k] k) (x : V)
    (hx : x ∈ W) : (tateModule.map (pointAction A σ)).baseChange Q x ∈ W := by
  have aut : geometricBaseAut σ = 𝟙 _ :=
    (isTerminalTensorUnit.ofIso (geometricUnitIso k)).hom_ext _ _
  have idT : tateModule.map (ℓ := 2) (pointAction A σ) = LinearMap.id := by
    ext t : 1
    apply Subtype.ext
    funext j
    change Additive.ofMul (geometricBaseAut σ ≫ (t.val j).toMul) = t.val j
    simp [aut]
  simpa only [idT, LinearMap.baseChange_id, LinearMap.id_apply] using hx

private theorem image_iff_precompose {C : Type*} [Category C] {X Y H A : C}
    (e : X ≅ Y) (i : H ⟶ A) (x : X ⟶ A) :
    (∃ h : X ⟶ H, h ≫ i = x) ↔ ∃ h : Y ⟶ H, h ≫ i = e.inv ≫ x := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨e.inv ≫ h, Category.assoc _ _ _⟩
  · rintro ⟨h,hx⟩
    exact ⟨e.hom ≫ h, by rw [Category.assoc, hx, e.hom_inv_id_assoc]⟩

variable {H : Over (Spec (.of k))} [GrpObj H] (i : H ⟶ A) [IsMonHom i]

/-- Convert the pointwise image in a quotient presentation into membership
in the subgroup of rational translations used for theta descent. -/
theorem kernelPointRange_iff_levelImage (W : Submodule Q V) (n : ℕ)
    (image : ∀ x : G, x ∈ levelImage W n ↔ ∃ z : GPoint (k := k) (K := k) ⟶ H, z ≫ i = x.toMul)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    x ∈ (kernelPointMap i).range ↔ (geometricSelfSections A).symm (Additive.ofMul x) ∈ levelImage W n := by
  exact (image_iff_precompose (geometricUnitIso k) i x).trans
    (image ((geometricSelfSections A).symm (Additive.ofMul x))).symm

theorem kernelPointRange_torsion (m : ℕ) (kills : i ≫ (𝟙 A)^m = 1)
    (x : (kernelPointMap i).range) : x.val ^ m = 1 := by
  obtain ⟨z, hz⟩ := x.property
  change z ≫ i = x.val at hz
  rw [← hz, ← Category.comp_id (z ≫ i), ← MonObj.comp_pow, Category.assoc, kills,
    MonObj.comp_one]

end
end Fpt.MilneConstant.TateGraph
