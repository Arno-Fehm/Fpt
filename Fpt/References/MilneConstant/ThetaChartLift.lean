import Batteries.Tactic.OpenPrivate
import Fpt.References.MilneConstant.ThetaSemilinearLift
import Fpt.References.MilneConstant.ThetaChartCocycle
import Fpt.References.MilneConstant.ThetaTranslationGluing
import Fpt.References.MilneConstant.ThetaSectionTransport
import Fpt.References.MilneConstant.ThetaInversionTransport
import WeilConjectures.AlgebraicGeometry.Modules.AffineDescent

/-! The overlap map on a translation chart is the theta lift of the translation, in the
category of modules over schemes. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TateGraph

universe u
noncomputable section
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback


section Chart

variable {k : Type u} [Field k]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable (i : H ⟶ A)
variable (J : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) (L : A.left.Modules)
variable (s : J →* ThetaGroup J L) (hs : Function.RightInverse s (thetaProjection J L))
variable (points : (𝟙_ (Over (Spec (.of k))) ⟶ H) →* J)
variable (hpoints : ∀ h, (points h).val = h ≫ i)
variable {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
variable (sq : ChosenPullback q.left q.left)

include hs hpoints in
private theorem lift_base (h : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    (s (points h)).val.2.asIso.inv.base = (kernelPointTranslation i h).left := by
  rw [thetaSection_lift_base J L s hs, hpoints]
  rfl

open private normalizedTransitionOf sectionLift sectionLift_base from Fpt.References.MilneConstant.ThetaChartCocycle

private theorem normalizedTransitionOf_eq {X : Scheme.{u}} (L : X.Modules)
    (v : moduleOverScheme L ⟶ moduleOverScheme L) (f : X ⟶ X) (h : v.base = f) :
    normalizedTransitionOf L v f h = (pullbackId X).hom.app L ≫ moduleFibreOver L v f h := by
  delta normalizedTransitionOf
  exact Eq.refl _

private theorem thetaSectionTransition_eq (h : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    thetaSectionTransition i J L s hs points hpoints h =
      normalizedTransitionOf L (sectionLift J L s points h) (kernelPointTranslation i h).left
        (sectionLift_base i J L s hs points hpoints h) := by
  delta thetaSectionTransition
  exact Eq.refl _

private theorem sectionLift_eq (h : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
   sectionLift J L s points h = (s (points h)).val.2.asIso.inv := by
  delta sectionLift
  exact Eq.refl _

omit [GrpObj A] in
theorem normalizedTransitionOf_congr (v w : moduleOverScheme L ⟶ moduleOverScheme L) (e : v = w) (f : A.left ⟶ A.left) (h : v.base = f) (h' : w.base = f) : 
   normalizedTransitionOf L v f h = normalizedTransitionOf L w f h' := by
  subst e; exact Eq.refl _

private theorem chart_total_fibre {X P : Scheme.{u}} (g : X ⟶ P) (p₁ p₂ : P ⟶ X) (t : X ⟶ X)
    (g₁ : g ≫ p₁ = 𝟙 X) (g₂ : g ≫ p₂ = t) (L : X.Modules) (e : (pb p₁).obj L ⟶ (pb p₂).obj L)
    (S : moduleOverScheme L ⟶ moduleOverScheme L) (hS : S.base = t)
    (m : (pb (𝟙 X)).obj L ⟶ (pb t).obj L)
    (hm : m = (pullbackId X).hom.app L ≫ moduleFibreOver L S t hS)
    (hc : (pullbackCompOfEq g p₁ (𝟙 X) g₁ L).inv ≫ (pb g).map e ≫
        (pullbackCompOfEq g p₂ t g₂ L).hom = m) :
    modulePullbackLift g ((pb p₁).obj L) ≫ (moduleAt P).map e ≫ modulePullbackLift p₂ L =
      modulePullbackLift g ((pb p₁).obj L) ≫ modulePullbackLift p₁ L ≫ S :=
  chart_total g p₁ p₂ t g₁ g₂ L e S hS (hc.trans hm)

private theorem compared_of_pullHom {X P : Scheme.{u}} (g : X ⟶ P) (p₁ p₂ : P ⟶ X) (t : X ⟶ X)
    (g₁ : g ≫ p₁ = 𝟙 X) (g₂ : g ≫ p₂ = t) (L : X.Modules)
    (e : (pb p₁).obj L ⟶ (pb p₂).obj L)
    (m : (pb (𝟙 X)).obj L ⟶ (pb t).obj L)
    (h : pullHom (F := modulePullbackPseudofunctor) (M₁ := L) (M₂ := L) (f₁ := p₁) (f₂ := p₂)
      e g (𝟙 X) t g₁ g₂ = m) :
    (pullbackCompOfEq g p₁ (𝟙 X) g₁ L).inv ≫ (pb g).map e ≫
        (pullbackCompOfEq g p₂ t g₂ L).hom =
      m := by
  rw [← h]
  exact (modulesPseudofunctor_pullHom_eq_pullbackCompOfEq e g (𝟙 X) t g₁ g₂).symm

private theorem transition_eq (h : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    thetaSectionTransition i J L s hs points hpoints h =
      (pullbackId A.left).hom.app L ≫ moduleFibreOver L (s (points h)).val.2.asIso.inv
        (kernelPointTranslation i h).left (lift_base i J L s hs points hpoints h) :=
  (thetaSectionTransition_eq i J L s hs points hpoints h).trans
    ((normalizedTransitionOf_congr L _ _ (sectionLift_eq J L s points h) _ (sectionLift_base i J L s hs points hpoints h)
      (lift_base i J L s hs points hpoints h)).trans (normalizedTransitionOf_eq L _ _ _))

/-- On a translation chart, the overlap map is the theta lift of the translation. -/
theorem thetaChart_total (e : (pb sq.p₁).obj L ⟶ (pb sq.p₂).obj L)
    (restricts : ∀ h, (pb (chosenTranslationGraph i ker sq h)).map e =
      thetaChartMap i J L s hs points hpoints ker sq h)
    (h : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    modulePullbackLift (chosenTranslationGraph i ker sq h) ((pb sq.p₁).obj L) ≫
        (moduleAt sq.pullback).map e ≫ modulePullbackLift sq.p₂ L =
      modulePullbackLift (chosenTranslationGraph i ker sq h) ((pb sq.p₁).obj L) ≫
        modulePullbackLift sq.p₁ L ≫ (s (points h)).val.2.asIso.inv :=
  chart_total_fibre (chosenTranslationGraph i ker sq h) sq.p₁ sq.p₂ (kernelPointTranslation i h).left
    (chosenTranslationGraph_p₁ i ker sq h) (chosenTranslationGraph_p₂ i ker sq h) L e
    (s (points h)).val.2.asIso.inv (lift_base i J L s hs points hpoints h)
    (thetaSectionTransition i J L s hs points hpoints h)
    (transition_eq i J L s hs points hpoints h)
    (compared_of_pullHom _ _ _ _ _ _ L e _
      (pullHom_thetaChart i J L s hs points hpoints ker sq e restricts h))

end Chart

end
end Fpt.MilneConstant
