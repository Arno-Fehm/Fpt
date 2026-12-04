import Fpt.References.MilneConstant.ThetaChartCocycle
import Fpt.References.MilneConstant.TranslationCechCriterion
import Fpt.References.MilneConstant.TateThetaScalars

/-! Descent of a tensor power through an isotropic finite étale subgroup. -/
namespace Fpt.MilneConstant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open CategoryTheory.Pseudofunctor.DescentData' CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TateGraph

universe u
noncomputable section
set_option quotPrecheck false
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable (i : H ⟶ A) [IsMonHom i] [Etale H.hom] {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
variable [IsAffineHom q.left] [Flat q.left] [Surjective q.left]
include ker

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A theta section gives effective descent on the quotient. -/
theorem exists_lineBundle_of_thetaSection
    (sq : ChosenPullback q.left q.left) (triple : ChosenPullback₃ sq sq sq)
    (L : A.left.Modules) [L.IsInvertible]
    (s : (kernelPointMap i).range →* ThetaGroup (kernelPointMap i).range L)
    (hs : Function.RightInverse s (thetaProjection (kernelPointMap i).range L)) :
    ∃ M : B.left.Modules, M.IsInvertible ∧ Nonempty ((Scheme.Modules.pullback q.left).obj M ≅ L) := by
  let J := (kernelPointMap i).range
  let points := (kernelPointMap i).rangeRestrict
  have hp : ∀ h, (points h).val = h ≫ i := fun _ => rfl
  obtain ⟨e, restricts, _⟩ := existsUnique_hom_on_translation_graphs i ker sq
    (thetaChartMap i J L s hs points hp ker sq)
  exact exists_lineBundle_of_translation_charts i ker sq triple L e
    (thetaChart_identity i J L s hs points hp ker sq e restricts)
    (thetaChart_comp i J L s hs points hp ker sq e restricts triple)

/-- An isotropic subgroup of the torsion points of an abelian variety admits
descent of the indicated tensor power to its quotient. -/
theorem exists_lineBundle_of_thetaIsotropic [IsAbelianVariety A]
    (L : A.left.Modules) [L.IsInvertible] (m : ℕ)
    (ht : ∀ x : (kernelPointMap i).range, x.val ^ m = 1)
    (hi : ∀ x y, thetaPairing (kernelPointMap i).range L m ht x y = 1) :
    ∃ M : B.left.Modules, M.IsInvertible ∧
      Nonempty ((Scheme.Modules.pullback q.left).obj M ≅ L.tensorPow m) := by
  obtain ⟨s, hs⟩ := thetaSection_of_isotropic (kernelPointMap i).range L m ht hi
  let sq := schemeOverlap q.left q.left
  exact exists_lineBundle_of_thetaSection i ker sq (schemeTripleOverlap sq) (L.tensorPow m) s hs

end
end Fpt.MilneConstant
