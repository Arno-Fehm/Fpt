import Fpt.References.MilneConstant.TateThetaPullback
import Fpt.References.MilneConstant.TateThetaScalars

/-! Equivariant pullback of automorphisms of a module over a scheme. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry

universe u
noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)

private abbrev forgetModules := CoGrothendieck.forget modulePullbackPseudofunctor

/-- Pairs of compatible scheme and module automorphisms across a pullback map. -/
def equivariantModuleAut : Subgroup (Aut X × Aut (moduleOverScheme L)) where
  carrier := {a | f ≫ a.2.asIso.inv.base = a.1.asIso.inv ≫ f}
  one_mem' := by
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    simp
  mul_mem' {a b} ha hb := by
    change f ≫ a.2.asIso.inv.base = a.1.asIso.inv ≫ f at ha
    change f ≫ b.2.asIso.inv.base = b.1.asIso.inv ≫ f at hb
    change f ≫ a.2.asIso.inv.base ≫ b.2.asIso.inv.base =
      (a.1.asIso.inv ≫ b.1.asIso.inv) ≫ f
    rw [← Category.assoc, ha, Category.assoc, hb, Category.assoc]
  inv_mem' {a} ha := by
    change f ≫ a.2.asIso.inv.base = a.1.asIso.inv ≫ f at ha
    change f ≫ a.2.asIso.hom.base = a.1.asIso.hom ≫ f
    let e : Y ≅ Y := forgetModules.mapIso a.2.asIso
    change f ≫ e.hom = a.1.asIso.hom ≫ f
    change f ≫ e.inv = a.1.asIso.inv ≫ f at ha
    apply (cancel_mono e.inv).mp
    rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id, ha]
    exact (a.1.asIso.hom_inv_id_assoc f).symm

private theorem equivariantModuleAut_hom (a : equivariantModuleAut f L) :
    f ≫ a.val.2.asIso.hom.base = a.val.1.asIso.hom ≫ f :=
  (a⁻¹).property

private theorem equivariantModuleAut_inv (a : equivariantModuleAut f L) :
    f ≫ a.val.2.asIso.inv.base = a.val.1.asIso.inv ≫ f :=
  a.property

/-- Pull back a compatible pair to an automorphism of the pulled-back module. -/
def modulePullbackAut : equivariantModuleAut f L →* Aut (moduleOverScheme ((Scheme.Modules.pullback f).obj L)) where
  toFun a := .of
    { hom := modulePullbackMap f L a.val.2.asIso.hom a.val.1.asIso.hom
        (equivariantModuleAut_hom f L a)
      inv := modulePullbackMap f L a.val.2.asIso.inv a.val.1.asIso.inv
        (equivariantModuleAut_inv f L a)
      hom_inv_id := by
        rw [modulePullbackMap_comp]
        simp only [Iso.hom_inv_id, modulePullbackMap_id]
      inv_hom_id := by
        rw [modulePullbackMap_comp]
        simp only [Iso.inv_hom_id, modulePullbackMap_id] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    exact modulePullbackMap_id f L
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    exact (modulePullbackMap_comp f L _ _ _ _ (equivariantModuleAut_hom f L b)
      (equivariantModuleAut_hom f L a)).symm

@[simp] theorem modulePullbackAut_inv_base (a : equivariantModuleAut f L) :
    ((modulePullbackAut f L a).asIso.inv).base = a.val.1.asIso.inv :=
  modulePullbackMap_base f L _ _ (equivariantModuleAut_inv f L a)

/-- A vertical automorphism is compatible with the identity on the source scheme. -/
def modulePullbackVerticalAut (a : Aut L) : equivariantModuleAut f L :=
  ⟨(1, (moduleAt Y).mapAut L a), by change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp⟩

/-- The pullback of a vertical automorphism is its ordinary module pullback. -/
theorem modulePullbackAut_vertical (a : Aut L) :
    modulePullbackAut f L (modulePullbackVerticalAut f L a) =
      (moduleAt X).mapAut _ ((Scheme.Modules.pullback f).mapAut L a) := by
  apply Aut.ext
  apply Iso.ext
  exact modulePullbackMap_moduleAt f L a.asIso.hom

end
end Fpt.MilneConstant
