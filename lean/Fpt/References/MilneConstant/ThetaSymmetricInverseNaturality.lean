import Fpt.References.MilneConstant.ThetaPullbackInterchange
import WeilConjectures.AlgebraicGeometry.Modules.PullbackUnit

/-! The inverse-factor comparison commutes with semilinear pullback. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor CategoryTheory.Functor AlgebraicGeometry
open CategoryTheory.Functor.IsStronglyCartesian MonoidalCategory MonObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 500000

private abbrev projection := CoGrothendieck.forget modulePullbackPseudofunctor

private theorem lift_cartesian {X Y : Scheme.{u}} (p : X ⟶ Y) (L : Y.Modules) :
    Functor.IsStronglyCartesian projection p (modulePullbackLift p L) :=
  CoGrothendieck.isStronglyCartesian_homCartesianLift (F := modulePullbackPseudofunctor) L p

private theorem vertical_cancel {X Y : Scheme.{u}} {p : X ⟶ Y} {L : Y.Modules}
    (l : X.Modules) (s : moduleOverScheme ((pullback p).obj L) ⟶ moduleOverScheme L)
    [Functor.IsStronglyCartesian projection p s]
    {a b : l ⟶ (pullback p).obj L}
    (h : (moduleAt X).map a ≫ s = (moduleAt X).map b ≫ s) : a = b := by
  let : IsHomLift projection (𝟙 X) ((moduleAt X).map a) :=
    (show projection.map ((moduleAt X).map a) = 𝟙 X from rfl) ▸
      CategoryTheory.IsHomLift.map projection _
  let : IsHomLift projection (𝟙 X) ((moduleAt X).map b) :=
    (show projection.map ((moduleAt X).map b) = 𝟙 X from rfl) ▸
      CategoryTheory.IsHomLift.map projection _
  have eq := Functor.IsStronglyCartesian.ext projection p s (𝟙 X) h
  have hf := CoGrothendieck.Hom.congr eq
  change a ≫ (pullbackId X).inv.app _ =
    (b ≫ (pullbackId X).inv.app _) ≫ eqToHom rfl at hf
  rw [eqToHom_refl, Category.comp_id] at hf
  exact (cancel_mono ((pullbackId X).app _).inv).mp hf

private theorem lift_compOfEq {X Y Z : Scheme.{u}} (g : X ⟶ Y) (p : Y ⟶ Z)
    (r : X ⟶ Z) (w : g ≫ p = r) (L : Z.Modules) :
    (moduleAt X).map (pullbackCompOfEq g p r w L).hom ≫ modulePullbackLift r L =
      modulePullbackLift g ((pullback p).obj L) ≫ modulePullbackLift p L := by
  subst r
  have hr : (pullbackCompOfEq g p (g ≫ p) rfl L).hom = (pullbackComp g p).hom.app L := by
    change (pullbackComp g p).hom.app L ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [hr]
  exact modulePullbackLift_comp g p L

private theorem map_comp_append {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b c : C} {d : D} (f : a ⟶ b) (g : b ⟶ c) (h : F.obj c ⟶ d) :
    F.map (f ≫ g) ≫ h = F.map f ≫ F.map g ≫ h :=
  (congrArg (· ≫ h) (F.map_comp f g)).trans (Category.assoc _ _ _)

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

set_option maxHeartbeats 1300000 in
/-- The pullback around the inversion square commutes with the semilinear comparison. -/
theorem pullbackDiamondComparison_semilinear (L : Y.Modules) :
    (G).map D[L].hom ≫ E[(F).obj L].hom ≫ (I).map C[L].hom =
      C[(J).obj L].hom ≫ D[L].hom := by
  let m := modulePullbackLift i ((F).obj L) ≫ modulePullbackLift p L
  -- The target module is canonically the fiber at the end of the composite.
  let c := (pullbackComp i p).app L
  let s := modulePullbackLift (i ≫ p) L
  have : Functor.IsStronglyCartesian projection (i ≫ p) s := lift_cartesian _ _
  apply (cancel_mono c.hom).mp
  apply vertical_cancel (p := i ≫ p) _ s
  let a := (G).map D[L].hom
  let b := E[(F).obj L].hom
  let d := (I).map C[L].hom
  let e := C[(J).obj L].hom
  let liftFunctor := moduleAt X
  change liftFunctor.map (a ≫ b ≫ d ≫ c.hom) ≫ s = liftFunctor.map (e ≫ D[L].hom ≫ c.hom) ≫ s
  have hm : (moduleAt X).map c.hom ≫ s = m := modulePullbackLift_comp i p L
  have hl : liftFunctor.map (a ≫ b ≫ d ≫ c.hom) ≫ s = liftFunctor.map a ≫ liftFunctor.map b ≫ liftFunctor.map d ≫ m :=
    (map_comp_append liftFunctor a _ s).trans
      (congrArg (liftFunctor.map a ≫ ·) ((map_comp_append liftFunctor b _ s).trans
        (congrArg (liftFunctor.map b ≫ ·) ((map_comp_append liftFunctor d _ s).trans
          (congrArg (liftFunctor.map d ≫ ·) hm)))))
  have hr : liftFunctor.map (e ≫ D[L].hom ≫ c.hom) ≫ s = liftFunctor.map e ≫ liftFunctor.map D[L].hom ≫ m :=
    (map_comp_append liftFunctor e _ s).trans
      (congrArg (liftFunctor.map e ≫ ·) ((map_comp_append liftFunctor D[L].hom _ s).trans
        (congrArg (liftFunctor.map D[L].hom ≫ ·) hm)))
  refine hl.trans (Eq.trans ?_ hr.symm)
  change (moduleAt X).map a ≫ (moduleAt X).map b ≫ (moduleAt X).map d ≫
    modulePullbackLift i ((F).obj L) ≫ modulePullbackLift p L =
    (moduleAt X).map e ≫ (moduleAt X).map D[L].hom ≫
      modulePullbackLift i ((F).obj L) ≫ modulePullbackLift p L
  have comparable := ((reassoc_of% (modulePullbackLift_naturality i C[L].hom))
    (modulePullbackLift p L)).trans
      (congrArg (modulePullbackLift i ((G).obj ((F).obj L)) ≫ ·) (lift_compOfEq g p p w L))
  have invLift := (reassoc_of% (modulePullbackLift_diamond g i i g wi ((F).obj L)))
    (modulePullbackLift p L)
  have natural := (reassoc_of% (modulePullbackLift_naturality g D[L].hom))
    (modulePullbackLift i ((F).obj L) ≫ modulePullbackLift p L)
  have diamond := modulePullbackLift_diamond p j i p wj L
  have left := (congrArg ((moduleAt X).map ((G).map D[L].hom) ≫ ·) invLift).trans
    (natural.trans (congrArg (modulePullbackLift g ((F).obj ((J).obj L)) ≫ ·) diamond))
  have right := (congrArg ((moduleAt X).map C[(J).obj L].hom ≫ ·) diamond).trans
    ((reassoc_of% (lift_compOfEq g p p w ((J).obj L))) (modulePullbackLift j L))
  exact (congrArg ((moduleAt X).map a ≫ (moduleAt X).map b ≫ ·) comparable).trans
    (left.trans right.symm)

end Square

end
end Fpt.MilneConstant
