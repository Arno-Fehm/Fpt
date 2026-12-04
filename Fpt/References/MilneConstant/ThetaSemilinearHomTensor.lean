import Fpt.References.MilneConstant.ThetaPullbackTensorUnitComparison

/-! Tensoring a semilinear-compatible morphism with a pulled-back factor. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme.Modules

universe u
noncomputable section

variable {X Y : Scheme.{u}} (p : X ⟶ Y)

local notation "F" => Scheme.Modules.pullback p
local notation "μ" => Functor.Monoidal.μIso

/-- Tensor a map of pulled-back modules with the identity on the
pullback of a fixed factor, using the tensorators on both objects. -/
def liftedTensorHom (T : Y.Modules) {M N : Y.Modules} (a : (F).obj M ⟶ (F).obj N) :
    (F).obj (T ⊗ M) ⟶ (F).obj (T ⊗ N) :=
  (μ F T M).inv ≫ (𝟙 ((F).obj T) ⊗ₘ a) ≫ (μ F T N).hom

theorem liftedTensorHom_map (T : Y.Modules) {M N : Y.Modules} (a : M ⟶ N) :
    liftedTensorHom p T ((F).map a) = (F).map (𝟙 T ⊗ₘ a) := by
  apply (cancel_epi (μ F T M).hom).mp
  rw [liftedTensorHom, Iso.hom_inv_id_assoc]
  simpa only [CategoryTheory.Functor.map_id, Functor.Monoidal.μIso_hom] using
    Functor.LaxMonoidal.μ_natural F (𝟙 T) a

variable (g : X ⟶ X) (w : g ≫ p = p)
local notation "G" => Scheme.Modules.pullback g
local notation "C[" L "]" => pullbackCompOfEq g p p w L

set_option maxHeartbeats 900000 in
/-- The tensor morphism intertwines the semilinear linearizations when
the given morphism does. -/
theorem liftedTensorHom_semilinear (T : Y.Modules) {M N : Y.Modules}
    (a : (F).obj M ⟶ (F).obj N)
    (h : (G).map a ≫ C[N].hom = C[M].hom ≫ a) :
    (G).map (liftedTensorHom p T a) ≫ C[T ⊗ N].hom =
      C[T ⊗ M].hom ≫ liftedTensorHom p T a := by
  apply (cancel_epi ((μ G ((F).obj T) ((F).obj M)).hom ≫ (G).map (μ F T M).hom)).mp
  have natural := Functor.LaxMonoidal.μ_natural_assoc G (𝟙 ((F).obj T)) a
    ((G).map (μ F T N).hom ≫ C[T ⊗ N].hom)
  simp only [CategoryTheory.Functor.map_id, ← Functor.Monoidal.μIso_hom] at natural
  simp only [liftedTensorHom, Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
  rw [← natural, pullbackCompOfEq_tensor g p p w T N,
    reassoc_of% (pullbackCompOfEq_tensor g p p w T M)]
  simp only [Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, h]

set_option maxHeartbeats 900000 in
/-- The pulled-back morphism out of the unit is fixed by the
semilinear comparison and the unit trivialization. -/
theorem pulled_unitHom_semilinear (L : Y.Modules) (b : 𝟙_ Y.Modules ⟶ L) :
    (pullbackObjUnitIso g).inv ≫ (G).map ((pullbackObjUnitIso p).inv ≫ (F).map b) ≫ C[L].hom =
      (pullbackObjUnitIso p).inv ≫ (F).map b := by
  let e := pullbackCompOfEq g p p w (𝟙_ Y.Modules)
  let bₚ := pullbackObjUnitIso p
  let b_g := pullbackObjUnitIso g
  let b_G := (G).mapIso bₚ
  have hn : (G).map ((F).map b) ≫ C[L].hom = e.hom ≫ (F).map b :=
    (pullbackComp g p ≪≫ pullbackCongr w).hom.naturality b
  have iso : e ≪≫ bₚ = b_G ≪≫ b_g := Iso.ext (pullbackCompOfEq_unit g p p w)
  have hunit : b_g.inv ≫ (G).map bₚ.inv ≫ e.hom = bₚ.inv := by
    have h := congrArg (fun c => c.inv ≫ e.hom) iso.symm
    change (b_g.inv ≫ (G).map bₚ.inv) ≫ e.hom = (bₚ.inv ≫ e.inv) ≫ e.hom at h
    exact (Category.assoc _ _ _).symm.trans <| h.trans <| (Category.assoc _ _ _).trans <|
      (congrArg (bₚ.inv ≫ ·) e.inv_hom_id).trans (Category.comp_id _)
  change b_g.inv ≫ (G).map (bₚ.inv ≫ (F).map b) ≫ C[L].hom = bₚ.inv ≫ (F).map b
  have hmap := congrArg (fun a => b_g.inv ≫ a ≫ C[L].hom) ((G).map_comp bₚ.inv ((F).map b))
  have hassoc := congrArg (b_g.inv ≫ ·)
    (Category.assoc ((G).map bₚ.inv) ((G).map ((F).map b)) C[L].hom)
  have hn' := congrArg (fun a => b_g.inv ≫ (G).map bₚ.inv ≫ a) hn
  have hend := congrArg (· ≫ (F).map b) hunit
  have h₁ := congrArg (b_g.inv ≫ ·)
    (Category.assoc ((G).map bₚ.inv) e.hom ((F).map b)).symm
  have h₂ := (Category.assoc b_g.inv ((G).map bₚ.inv ≫ e.hom) ((F).map b)).symm
  exact hmap.trans <| hassoc.trans <| hn'.trans <| h₁.trans <| h₂.trans hend

end
end Fpt.MilneConstant
