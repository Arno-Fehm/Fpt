import Fpt.References.MilneConstant.GroundPolarizedQuotient
import Fpt.References.MilneConstant.ThetaChartCocycle
import Fpt.References.MilneConstant.ThetaCechDescent
import Fpt.References.MilneConstant.TranslationCechCriterion

/-! The overlap isomorphism determined by a geometric theta section. -/
namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable (i : H ⟶ A) [IsMonHom i] [Etale H.hom] {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
variable (sq : ChosenPullback q.left q.left) (triple : ChosenPullback₃ sq sq sq)

local notation "Point" => (𝟙_ (Over (Spec (.of k))) ⟶ H)

set_option maxHeartbeats 1300000 in
/-- The theta section gives the actual overlap isomorphism, with its unit and
cocycle laws and the specified maps on every translation chart. -/
theorem exists_geometric_overlapLinearization_of_thetaSection
    (J : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) (L : A.left.Modules)
    (s : J →* ThetaGroup J L) (hs : Function.RightInverse s (thetaProjection J L))
    (pts : Point →* J) (hp : ∀ h, (pts h).val = h ≫ i)
    (e : (Scheme.Modules.pullback sq.p₁).obj L ⟶ (Scheme.Modules.pullback sq.p₂).obj L)
    (restricts : ∀ h : Point,
      (Scheme.Modules.pullback (chosenTranslationGraph i ker sq h)).map e =
        thetaChartMap i J L s hs pts hp ker sq h) :
    ∃ ell : OverlapLinearization q.left sq triple L, ell.iso.hom = e := by
  obtain ⟨unit, comp⟩ := cechLaws_of_translation_charts i ker sq triple L e
    (thetaChart_identity i J L s hs pts hp ker sq e restricts)
    (thetaChart_comp i J L s hs pts hp ker sq e restricts triple)
  letI : IsIso e := isIso_of_cechLaws q.left sq triple L e unit comp
  exact ⟨⟨asIso e, unit, comp⟩, rfl⟩

end
end Fpt.MilneConstant.TateGraph
