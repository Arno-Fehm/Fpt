import Fpt.References.MilneConstant.TateThetaGroup
import WeilConjectures.AlgebraicGeometry.PullbackTensorComposition

/-! Tensor products of line-bundle morphisms over translations. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry
open MonoidalCategory Scheme.Modules

universe u
noncomputable section

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Tensor two module morphisms lying over the same base map. -/
def moduleTensorFiber (f : X ⟶ X) (a : M ⟶ (Scheme.Modules.pullback f).obj M)
    (b : N ⟶ (Scheme.Modules.pullback f).obj N) :
    M ⊗ N ⟶ (Scheme.Modules.pullback f).obj (M ⊗ N) :=
  (a ⊗ₘ b) ≫ (Functor.Monoidal.μIso (Scheme.Modules.pullback f) M N).hom

set_option backward.isDefEq.respectTransparency false in
/-- The tensor of two lifted maps respects the composition of lifted maps. -/
theorem moduleTensorFiber_comp (f g : X ⟶ X)
    (a : M ⟶ (Scheme.Modules.pullback f).obj M) (b : N ⟶ (Scheme.Modules.pullback f).obj N)
    (c : M ⟶ (Scheme.Modules.pullback g).obj M) (d : N ⟶ (Scheme.Modules.pullback g).obj N) :
    moduleTensorFiber (f ≫ g)
        (a ≫ (Scheme.Modules.pullback f).map c ≫ (pullbackComp f g).hom.app M)
        (b ≫ (Scheme.Modules.pullback f).map d ≫ (pullbackComp f g).hom.app N) =
      moduleTensorFiber f a b ≫ (Scheme.Modules.pullback f).map (moduleTensorFiber g c d) ≫
        (pullbackComp f g).hom.app (M ⊗ N) := by
  simp only [moduleTensorFiber, (Scheme.Modules.pullback f).map_comp, ← tensorHom_comp_tensorHom,
    Category.assoc]
  rw [← pullbackComp_tensor f g M N]
  simp only [Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural_assoc]

/-- A module map to a pullback gives a morphism over its base in the total category. -/
abbrev moduleMorOver (f : X ⟶ X) (a : M ⟶ (Scheme.Modules.pullback f).obj M) :
    moduleOverScheme M ⟶ moduleOverScheme M :=
  ⟨f, a⟩

theorem moduleMorOver_tensor_comp (f g : X ⟶ X)
    (a : M ⟶ (Scheme.Modules.pullback f).obj M) (b : N ⟶ (Scheme.Modules.pullback f).obj N)
    (c : M ⟶ (Scheme.Modules.pullback g).obj M) (d : N ⟶ (Scheme.Modules.pullback g).obj N) :
    moduleMorOver (f ≫ g)
        (moduleTensorFiber (f ≫ g)
          (a ≫ (Scheme.Modules.pullback f).map c ≫ (pullbackComp f g).hom.app M)
          (b ≫ (Scheme.Modules.pullback f).map d ≫ (pullbackComp f g).hom.app N)) =
      moduleMorOver f (moduleTensorFiber f a b) ≫ moduleMorOver g (moduleTensorFiber g c d) := by
  apply CoGrothendieck.Hom.ext _ _ (show f ≫ g = f ≫ g from rfl)
  change _ = (_ ≫ _ ≫ _) ≫ eqToHom rfl
  rw [eqToHom_refl, Category.comp_id]
  exact moduleTensorFiber_comp f g a b c d

/-- Tensor two morphisms in the module category with a common base. -/
def moduleTensorMor (a : moduleOverScheme M ⟶ moduleOverScheme M)
    (b : moduleOverScheme N ⟶ moduleOverScheme N) (h : a.base = b.base) :
    moduleOverScheme (M ⊗ N) ⟶ moduleOverScheme (M ⊗ N) :=
  moduleMorOver a.base (moduleTensorFiber a.base a.fiber
    (b.fiber ≫ eqToHom (h.symm ▸ rfl)))

@[simp] theorem moduleTensorMor_base (a : moduleOverScheme M ⟶ moduleOverScheme M)
    (b : moduleOverScheme N ⟶ moduleOverScheme N) (h : a.base = b.base) :
    (moduleTensorMor a b h).base = a.base := rfl

theorem moduleTensorMor_comp
    (a c : moduleOverScheme M ⟶ moduleOverScheme M)
    (b d : moduleOverScheme N ⟶ moduleOverScheme N) (h : a.base = b.base) (h' : c.base = d.base) :
    moduleTensorMor (a ≫ c) (b ≫ d) (congrArg₂ (· ≫ ·) h h') =
      moduleTensorMor a b h ≫ moduleTensorMor c d h' := by
  obtain ⟨f, a⟩ := a
  obtain ⟨f', b⟩ := b
  obtain ⟨g, c⟩ := c
  obtain ⟨g', d⟩ := d
  change f = f' at h
  change g = g' at h'
  subst f' g'
  exact moduleMorOver_tensor_comp f g a b c d

@[simp] theorem moduleTensorMor_id :
    moduleTensorMor (𝟙 (moduleOverScheme M)) (𝟙 (moduleOverScheme N)) rfl =
      𝟙 (moduleOverScheme (M ⊗ N)) := by
  let t := moduleTensorMor (𝟙 (moduleOverScheme M)) (𝟙 (moduleOverScheme N)) rfl
  let e : M ⊗ N ≅ M ⊗ N :=
    ((((Scheme.Modules.pullbackId X).app M).symm ⊗ᵢ
        ((Scheme.Modules.pullbackId X).app N).symm) ≪≫
      Functor.Monoidal.μIso (Scheme.Modules.pullback (𝟙 X)) M N) ≪≫
      (Scheme.Modules.pullbackId X).app (M ⊗ N)
  have he : t = (moduleAt X).map e.hom := by
    have hbase : t.base = ((moduleAt X).map e.hom).base := rfl
    apply CoGrothendieck.Hom.ext _ _ hbase
    change moduleTensorFiber (𝟙 X) ((Scheme.Modules.pullbackId X).inv.app M)
          (((Scheme.Modules.pullbackId X).inv.app N) ≫ eqToHom rfl) =
      (e.hom ≫ (Scheme.Modules.pullbackId X).inv.app (M ⊗ N)) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id, e, Iso.trans_hom, Category.assoc, moduleTensorFiber]
    have h := ((Scheme.Modules.pullbackId X).app (M ⊗ N)).hom_inv_id
    change ((Scheme.Modules.pullbackId X).app (M ⊗ N)).hom ≫
      (Scheme.Modules.pullbackId X).inv.app (M ⊗ N) = _ at h
    rw [h, Category.comp_id]
    rfl
  have : IsIso t := he.symm ▸ ((moduleAt X).mapIso e).isIso_hom
  have hcomp : t ≫ t = t := by
    simpa only [Category.id_comp] using (moduleTensorMor_comp
      (𝟙 (moduleOverScheme M)) (𝟙 (moduleOverScheme M))
      (𝟙 (moduleOverScheme N)) (𝟙 (moduleOverScheme N)) rfl rfl).symm
  exact (cancel_mono t).mp (hcomp.trans (Category.id_comp t).symm)

theorem moduleTensorMor_vertical (a : M ⟶ M) (b : N ⟶ N) :
    moduleTensorMor ((moduleAt X).map a) ((moduleAt X).map b) rfl =
      (moduleAt X).map (a ⊗ₘ b) := by
  have h := CoGrothendieck.Hom.congr (moduleTensorMor_id (M := M) (N := N))
  change (((Scheme.Modules.pullbackId X).inv.app M ⊗ₘ
      ((Scheme.Modules.pullbackId X).inv.app N ≫ eqToHom rfl)) ≫
        (Functor.Monoidal.μIso (Scheme.Modules.pullback (𝟙 X)) M N).hom) =
    (Scheme.Modules.pullbackId X).inv.app (M ⊗ N) ≫ eqToHom rfl at h
  simp only [eqToHom_refl, Category.comp_id] at h
  have hbase : (moduleTensorMor ((moduleAt X).map a) ((moduleAt X).map b) rfl).base =
      ((moduleAt X).map (a ⊗ₘ b)).base := rfl
  apply CoGrothendieck.Hom.ext _ _ hbase
  change moduleTensorFiber (𝟙 X) (a ≫ (Scheme.Modules.pullbackId X).inv.app M)
      ((b ≫ (Scheme.Modules.pullbackId X).inv.app N) ≫ eqToHom rfl) =
    ((a ⊗ₘ b) ≫ (Scheme.Modules.pullbackId X).inv.app (M ⊗ N)) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.comp_id, moduleTensorFiber, ← tensorHom_comp_tensorHom,
    Category.assoc, h]

private theorem inverseBase_eq {a : Aut (moduleOverScheme M)} {b : Aut (moduleOverScheme N)}
    (h : a.asIso.inv.base = b.asIso.inv.base) : a.asIso.hom.base = b.asIso.hom.base := by
  let F := CoGrothendieck.forget modulePullbackPseudofunctor
  let e := F.mapIso a.asIso
  let e' := F.mapIso b.asIso
  have he : e.symm = e'.symm := Iso.ext (show e.inv = e'.inv from h)
  exact congrArg (fun w : X ≅ X => w.inv) he

/-- Pairs of module automorphisms that lie over the same base automorphism. -/
def moduleTensorAutDomain (M N : X.Modules) :
    Subgroup (Aut (moduleOverScheme M) × Aut (moduleOverScheme N)) where
  carrier := {a | a.1.asIso.inv.base = a.2.asIso.inv.base}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.1.asIso.inv.base ≫ b.1.asIso.inv.base =
      a.2.asIso.inv.base ≫ b.2.asIso.inv.base
    exact congrArg₂ (· ≫ ·) ha hb
  inv_mem' := fun ha => inverseBase_eq ha

private theorem moduleTensorAutDomain_inv_base (a : moduleTensorAutDomain M N) :
    a.val.1.asIso.inv.base = a.val.2.asIso.inv.base := a.property

/-- Tensor product of compatible module automorphisms. -/
def moduleTensorAut (M N : X.Modules) :
    moduleTensorAutDomain M N →* Aut (moduleOverScheme (M ⊗ N)) where
  toFun a := .of
    { hom := moduleTensorMor a.val.1.asIso.hom a.val.2.asIso.hom
        (inverseBase_eq (moduleTensorAutDomain_inv_base a))
      inv := moduleTensorMor a.val.1.asIso.inv a.val.2.asIso.inv (moduleTensorAutDomain_inv_base a)
      hom_inv_id := by
        rw [← moduleTensorMor_comp]
        simp only [Iso.hom_inv_id, moduleTensorMor_id]
      inv_hom_id := by
        rw [← moduleTensorMor_comp]
        simp only [Iso.inv_hom_id, moduleTensorMor_id] }
  map_one' := Aut.ext (Iso.ext moduleTensorMor_id)
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    exact moduleTensorMor_comp b.val.1.asIso.hom a.val.1.asIso.hom
      b.val.2.asIso.hom a.val.2.asIso.hom
      (inverseBase_eq (moduleTensorAutDomain_inv_base b))
      (inverseBase_eq (moduleTensorAutDomain_inv_base a))

@[simp] theorem moduleTensorAut_inv_base (a : moduleTensorAutDomain M N) :
    ((moduleTensorAut M N a).asIso.inv).base = a.val.1.asIso.inv.base := rfl

end
end Fpt.MilneConstant
