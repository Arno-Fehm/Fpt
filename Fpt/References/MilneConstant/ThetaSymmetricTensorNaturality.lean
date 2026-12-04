import Fpt.References.MilneConstant.ThetaSymmetricInverseNaturality
import Fpt.References.MilneConstant.ThetaPullbackTensorUnitComparison

/-! Tensor compatibility of the semilinear comparison for symmetrization. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor CategoryTheory.Functor AlgebraicGeometry
open CategoryTheory.Functor.IsStronglyCartesian MonoidalCategory MonObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 500000

private theorem naturalIsoSymm_app {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) : e.symm.app X = (e.app X).symm := rfl

section Square

variable {X Y : Scheme.{u}} (p : X ⟶ Y) (g i : X ⟶ X) (j : Y ⟶ Y)
  (w : g ≫ p = p) (wi : g ≫ i = i ≫ g) (wj : p ≫ j = i ≫ p)

local notation "F" => Scheme.Modules.pullback p
local notation "G" => Scheme.Modules.pullback g
local notation "I" => Scheme.Modules.pullback i
local notation "J" => Scheme.Modules.pullback j
local notation "C[" L "]" => pullbackCompOfEq g p p w L
local notation "D[" L "]" => (pullbackDiamondComparison p j i p wj).app L
local notation "E[" L "]" => (pullbackDiamondComparison g i i g wi).app L

local notation "μ" => Functor.Monoidal.μIso

/-- The pullback tensorators preserve the comparison of the two symmetrized factors. -/
theorem pullbackSymmetricTensor_semilinear (L : Y.Modules) :
    (G).map ((μ F L ((J).obj L)).inv ≫ (𝟙 ((F).obj L) ⊗ₘ D[L].hom)) ≫
      (μ G ((F).obj L) ((I).obj ((F).obj L))).inv ≫
      (C[L].hom ⊗ₘ (E[(F).obj L].hom ≫ (I).map C[L].hom)) =
    C[L ⊗ (J).obj L].hom ≫ (μ F L ((J).obj L)).inv ≫ (𝟙 ((F).obj L) ⊗ₘ D[L].hom) := by
  apply (cancel_epi ((μ G ((F).obj L) ((F).obj ((J).obj L))).hom ≫ ((G).map (μ F L ((J).obj L)).hom))).mp
  have natural := Functor.LaxMonoidal.μ_natural G (𝟙 ((F).obj L)) D[L].hom
  simp only [CategoryTheory.Functor.map_id, ← Functor.Monoidal.μIso_hom] at natural
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
  rw [← reassoc_of% natural, Iso.hom_inv_id_assoc,
    reassoc_of% (pullbackCompOfEq_tensor g p p w L ((J).obj L)), Iso.hom_inv_id_assoc]
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    pullbackDiamondComparison_semilinear p g i j w wi wj]

/-- The tensor comparison expressed with the composition isomorphisms used
in the geometric definitions. -/
theorem pullbackSymmetricTensor_semilinear_explicit (L : Y.Modules) :
    let e := (pullbackComp p j).app L ≪≫ (pullbackCongr wj).app L ≪≫ ((pullbackComp i p).app L).symm
    let c := (μ F L ((J).obj L)).symm ≪≫ (Iso.refl ((F).obj L) ⊗ᵢ e)
    let e₀ := (pullbackComp g p).app L ≪≫ (pullbackCongr w).app L
    let e₁ := (pullbackComp g i).app ((F).obj L) ≪≫ (pullbackCongr wi).app ((F).obj L) ≪≫
      ((pullbackComp i g).app ((F).obj L)).symm ≪≫ (I).mapIso e₀
    let sg := (μ G ((F).obj L) ((I).obj ((F).obj L))).symm ≪≫ (e₀ ⊗ᵢ e₁)
    let s₀ := (pullbackComp g p).app (L ⊗ (J).obj L) ≪≫ (pullbackCongr w).app (L ⊗ (J).obj L)
    (G).map c.hom ≫ sg.hom = s₀.hom ≫ c.hom := by
  dsimp only
  simpa only [pullbackDiamondComparison, pullbackCompOfEq, NatIso.trans_app, naturalIsoSymm_app,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, tensorIso_hom, CategoryTheory.Functor.mapIso_hom,
    Category.assoc] using pullbackSymmetricTensor_semilinear p g i j w wi wj L

end Square

end
end Fpt.MilneConstant
