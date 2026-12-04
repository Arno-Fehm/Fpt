import Fpt.References.MilneConstant.ThetaRelativeOverlapTransition
import WeilConjectures.AlgebraicGeometry.Modules.PullbackUnit

/-! Aligning the base-changed overlap isomorphism with the geometric
pullbacks along the two kernel-action projections. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor.DescentData'
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

variable {X Y X' Y' : Scheme.{u}}
  (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
  (square : a ≫ f = f' ≫ b)
  (s : ChosenPullback f f) (s' : ChosenPullback f' f')
  (δ : s'.pullback ⟶ s.pullback)
  (p₁ : s'.p₁ ≫ a = δ ≫ s.p₁) (p₂ : s'.p₂ ≫ a = δ ≫ s.p₂)
  (L : X.Modules)

/-- Identify the two iterated pullbacks on a component of the overlap
under its commutative square of projections. -/
def overlapProjectionComparison {D D' : Scheme.{u}}
    (p : D ⟶ X) (p' : D' ⟶ X') (v : D' ⟶ D) (w : p' ≫ a = v ≫ p) :
    (Scheme.Modules.pullback p').obj ((Scheme.Modules.pullback a).obj L) ≅
      (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback p).obj L) :=
  pullbackCompOfEq p' a (v ≫ p) w L ≪≫ ((pullbackComp v p).app L).symm

local notation "𝒞" => modulesPseudofunctor

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The changed overlap transition is the pullback of the ground map
conjugated by the comparisons for the two projections. -/
theorem relativeOverlapTransition_eq_projectionComparisons
    (e : (Scheme.Modules.pullback s.p₁).obj L ⟶ (Scheme.Modules.pullback s.p₂).obj L) :
    relativeOverlapTransition 𝒞 f f' a b square s L e s'.p s'.p₁ s'.p₂ s'.hp₁ s'.hp₂ =
      (overlapProjectionComparison a L s.p₁ s'.p₁ δ p₁).hom ≫
        (Scheme.Modules.pullback δ).map e ≫
          (overlapProjectionComparison a L s.p₂ s'.p₂ δ p₂).inv := by
  have hp : s'.p ≫ b = δ ≫ s.p := by
    calc
      _ = (s'.p₁ ≫ f') ≫ b := congrArg (· ≫ b) s'.hp₁.symm
      _ = s'.p₁ ≫ f' ≫ b := Category.assoc _ _ _
      _ = s'.p₁ ≫ a ≫ f := congrArg (s'.p₁ ≫ ·) square.symm
      _ = (s'.p₁ ≫ a) ≫ f := (Category.assoc _ _ _).symm
      _ = (δ ≫ s.p₁) ≫ f := congrArg (· ≫ f) p₁
      _ = _ := (Category.assoc _ _ _).trans (congrArg (δ ≫ ·) s.hp₁)
  have h := relativeOverlapTransition_eq 𝒞 f f' a b square s L e
    s'.p s'.p₁ s'.p₂ s'.hp₁ s'.hp₂ (δ ≫ s.p) (δ ≫ s.p₁) (δ ≫ s.p₂) hp p₁ p₂
  have key := pullHom'_eq_pullHom (F := 𝒞) (f := fun _ : Unit => f) (sq := fun _ _ => s)
    (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e)
    (δ ≫ s.p) (i₁ := ()) (i₂ := ()) (δ ≫ s.p₁) (δ ≫ s.p₂) δ
    ((Category.assoc _ _ _).trans (congrArg (δ ≫ ·) s.hp₁))
    ((Category.assoc _ _ _).trans (congrArg (δ ≫ ·) s.hp₂)) rfl rfl
  have hl := modulesPseudofunctor_mapComp'_inv_app_eq a s'.p₁ (δ ≫ s.p₁) p₁ L
  have hr := modulesPseudofunctor_mapComp'_hom_app_eq a s'.p₂ (δ ≫ s.p₂) p₂ L
  have hm := key.trans (modulesPseudofunctor_pullHom_eq e δ)
  have hsep := congrArg₂ (· ≫ ·) hl (congrArg₂ (· ≫ ·) hm hr)
  have hassoc := (Category.assoc (pullbackCompOfEq s'.p₁ a (δ ≫ s.p₁) p₁ L).hom
    ((pullbackComp δ s.p₁).inv.app L)
    ((Scheme.Modules.pullback δ).map e ≫ (pullbackComp δ s.p₂).hom.app L ≫
      (pullbackCompOfEq s'.p₂ a (δ ≫ s.p₂) p₂ L).inv)).symm
  exact h.trans (hsep.trans hassoc)

end
end Fpt.MilneConstant.TateGraph
