import Fpt.References.MilneConstant.TateThetaGroup
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-! Pullback of translation lifts along an equivariant morphism. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor CategoryTheory.Functor AlgebraicGeometry
open CategoryTheory.Functor.IsStronglyCartesian Opposite

universe u
noncomputable section

private abbrev moduleProjection := CoGrothendieck.forget modulePullbackPseudofunctor

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)

/-- The Cartesian lift of a map of schemes to the category of modules over schemes. -/
abbrev modulePullbackLift :
    moduleOverScheme ((Scheme.Modules.pullback f).obj L) ⟶ moduleOverScheme L :=
  CoGrothendieck.cartesianLift (F := modulePullbackPseudofunctor) L f

private instance modulePullbackLift_isCartesian :
    IsStronglyCartesian moduleProjection f (modulePullbackLift f L) :=
  CoGrothendieck.isStronglyCartesian_homCartesianLift (F := modulePullbackPseudofunctor) L f

private theorem moduleHomLift {a b : CoGrothendieck modulePullbackPseudofunctor}
    {g : a.base ⟶ b.base} (t : a ⟶ b) (ht : t.base = g) : IsHomLift moduleProjection g t :=
  ht ▸ IsHomLift.map moduleProjection t

private theorem module_homLift_base {a b : CoGrothendieck modulePullbackPseudofunctor}
    {g : a.base ⟶ b.base} (t : a ⟶ b) [h : IsHomLift moduleProjection g t] : t.base = g :=
  (@IsHomLift.eq_of_isHomLift _ _ _ _ moduleProjection a b g t h).symm

/-- Pull back a module morphism over a commuting square of scheme endomorphisms. -/
def modulePullbackMap (t : moduleOverScheme L ⟶ moduleOverScheme L) (g : X ⟶ X)
    (h : f ≫ t.base = g ≫ f) :
    moduleOverScheme ((Scheme.Modules.pullback f).obj L) ⟶
      moduleOverScheme ((Scheme.Modules.pullback f).obj L) :=
  letI : IsHomLift moduleProjection (f ≫ t.base) (modulePullbackLift f L ≫ t) :=
    moduleHomLift _ rfl
  IsStronglyCartesian.map moduleProjection f (modulePullbackLift f L) h
    (modulePullbackLift f L ≫ t)

@[simp] theorem modulePullbackMap_base (t : moduleOverScheme L ⟶ moduleOverScheme L)
    (g : X ⟶ X) (h : f ≫ t.base = g ≫ f) : (modulePullbackMap f L t g h).base = g := by
  unfold modulePullbackMap
  exact module_homLift_base _

@[reassoc (attr := simp)] theorem modulePullbackMap_fac
    (t : moduleOverScheme L ⟶ moduleOverScheme L) (g : X ⟶ X) (h : f ≫ t.base = g ≫ f) :
    modulePullbackMap f L t g h ≫ modulePullbackLift f L = modulePullbackLift f L ≫ t := by
  have : IsHomLift moduleProjection (f ≫ t.base) (modulePullbackLift f L ≫ t) :=
    moduleHomLift _ rfl
  unfold modulePullbackMap
  exact IsStronglyCartesian.fac moduleProjection f (modulePullbackLift f L) h
    (modulePullbackLift f L ≫ t)

theorem modulePullbackMap_uniq (t : moduleOverScheme L ⟶ moduleOverScheme L)
    (g : X ⟶ X) (h : f ≫ t.base = g ≫ f)
    (v : moduleOverScheme ((Scheme.Modules.pullback f).obj L) ⟶
      moduleOverScheme ((Scheme.Modules.pullback f).obj L))
    (hv : v.base = g) (hs : v ≫ modulePullbackLift f L = modulePullbackLift f L ≫ t) :
    v = modulePullbackMap f L t g h := by
  have := moduleHomLift v hv
  have := moduleHomLift (modulePullbackMap f L t g h) (modulePullbackMap_base f L t g h)
  apply IsStronglyCartesian.ext moduleProjection f (modulePullbackLift f L) g
  rw [hs, modulePullbackMap_fac]

@[simp] theorem modulePullbackMap_id :
    modulePullbackMap f L (𝟙 _) (𝟙 X) (by change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp) = 𝟙 _ := by
  symm
  exact modulePullbackMap_uniq f L _ _ _ _ rfl (by simp)

theorem modulePullbackMap_comp (t t' : moduleOverScheme L ⟶ moduleOverScheme L)
    (g g' : X ⟶ X) (h : f ≫ t.base = g ≫ f) (h' : f ≫ t'.base = g' ≫ f) :
    modulePullbackMap f L t g h ≫ modulePullbackMap f L t' g' h' =
      modulePullbackMap f L (t ≫ t') (g ≫ g') (by
        change f ≫ t.base ≫ t'.base = (g ≫ g') ≫ f
        rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) := by
  apply modulePullbackMap_uniq
  · change (modulePullbackMap f L t g h).base ≫ (modulePullbackMap f L t' g' h').base = g ≫ g'
    rw [modulePullbackMap_base, modulePullbackMap_base]
  · simp only [Category.assoc, modulePullbackMap_fac, modulePullbackMap_fac_assoc]

/-- On automorphisms over the identity, the lift is the ordinary module pullback. -/
theorem modulePullbackMap_moduleAt (u : L ⟶ L) :
    modulePullbackMap f L ((moduleAt Y).map u) (𝟙 X)
      (by change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp) =
        (moduleAt X).map ((Scheme.Modules.pullback f).map u) := by
  let c := modulePullbackLift f L
  let S := (Scheme.Modules.pullback f).obj L
  let v : moduleOverScheme S ⟶ moduleOverScheme L :=
    ⟨f, (Scheme.Modules.pullback f).map u⟩
  have hl : (moduleAt X).map ((Scheme.Modules.pullback f).map u) ≫ c = v := by
    apply CoGrothendieck.Hom.ext _ _ (Category.id_comp f)
    have h := CoGrothendieck.Hom.congr (Category.id_comp c)
    have hp := congrArg (fun q : X ⟶ Y => (Scheme.Modules.pullback q).obj L)
      (Category.id_comp f).symm
    change (((Scheme.Modules.pullback f).map u ≫ (Scheme.Modules.pullbackId X).inv.app S) ≫
        (Scheme.Modules.pullback (𝟙 X)).map (𝟙 S) ≫
        (Scheme.Modules.pullbackComp (𝟙 X) f).hom.app L) =
          (Scheme.Modules.pullback f).map u ≫ eqToHom hp
    change (Scheme.Modules.pullbackId X).inv.app S ≫
        (Scheme.Modules.pullback (𝟙 X)).map (𝟙 S) ≫
        (Scheme.Modules.pullbackComp (𝟙 X) f).hom.app L = 𝟙 S ≫ eqToHom hp at h
    simpa only [Category.assoc, Category.id_comp] using
      congrArg ((Scheme.Modules.pullback f).map u ≫ ·) h
  have hr : c ≫ (moduleAt Y).map u = v := by
    apply CoGrothendieck.Hom.ext _ _ (Category.comp_id f)
    have h := CoGrothendieck.Hom.congr (Category.comp_id c)
    have hp := congrArg (fun q : X ⟶ Y => (Scheme.Modules.pullback q).obj L)
      (Category.comp_id f).symm
    change 𝟙 S ≫ (Scheme.Modules.pullback f).map (u ≫ (Scheme.Modules.pullbackId Y).inv.app L) ≫
        (Scheme.Modules.pullbackComp f (𝟙 Y)).hom.app L =
          (Scheme.Modules.pullback f).map u ≫ eqToHom hp
    change 𝟙 S ≫ (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId Y).inv.app L) ≫
        (Scheme.Modules.pullbackComp f (𝟙 Y)).hom.app L = 𝟙 S ≫ eqToHom hp at h
    rw [Category.id_comp, (Scheme.Modules.pullback f).map_comp, Category.assoc]
    simpa only [Category.id_comp] using congrArg ((Scheme.Modules.pullback f).map u ≫ ·) h
  symm
  exact modulePullbackMap_uniq f L _ _ _ _ rfl (hl.trans hr.symm)

end
end Fpt.MilneConstant
