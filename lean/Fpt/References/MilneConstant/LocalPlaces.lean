import Fpt.References.MilneTate.FunctionFieldPlaces
import Nyll.AlgebraicCurves.Places.Completion

/-! Every completed place of a finite extension of `k(T)` contains the
completion used in the manuscript at the restricted place. -/
namespace Fpt.MilneConstant
open Fpt.CompletedPlace Fpt.MilneTate IsDedekindDomain
noncomputable section
variable {k : Type} [Field k]

/-- The ground function field embedded in its completion. -/
abbrev completionInclusion {E : Type} [Field E] [Algebra k E] (w : AlgebraicCurve.Place k E) :
    E →+* w.adicCompletion := algebraMap E w.adicCompletion

private def rationalCompletion (p : Place k) {v : AlgebraicCurve.Place k (RatFunc k)}
    (hv : curvePlace k p = v) : FieldAt p ≃+* v.adicCompletion := by
  subst v
  exact (curvePlaceCompletion k p).trans
    (HeightOneSpectrum.adicCompletion.equiv (RatFunc k) (curvePlace k p).heightOneSpectrum).symm

private theorem rationalCompletion_inclusion (p : Place k) {v : AlgebraicCurve.Place k (RatFunc k)}
    (hv : curvePlace k p = v) (x : RatFunc k) :
    rationalCompletion p hv (inclusion p x) = algebraMap (RatFunc k) v.adicCompletion x := by
  subst v
  change (HeightOneSpectrum.adicCompletion.equiv (RatFunc k) (curvePlace k p).heightOneSpectrum).symm
    (curvePlaceCompletion k p (inclusion p x)) = _
  rw [curvePlaceCompletion_inclusion]
  rfl

variable {L : Type} [Field L] [Algebra k L] [Algebra (RatFunc k) L]
  [IsScalarTower k (RatFunc k) L] [Algebra.IsIntegral (RatFunc k) L]
  (w : AlgebraicCurve.Place k L)

/-- The place downstairs, with the point at infinity included. -/
def basePlace : Place k := (curvePlaceEquiv k).symm (w.restrict (RatFunc k))

theorem curvePlace_basePlace : curvePlace k (basePlace w) = w.restrict (RatFunc k) :=
  (curvePlaceEquiv k).apply_symm_apply _

/-- Embedding of the downstairs completion in the upstairs completion. -/
def completionExtension : FieldAt (basePlace w) →+* w.adicCompletion :=
  (w.kw_ffgc_adicCompletionComap (RatFunc k)).comp
    (rationalCompletion (basePlace w) (curvePlace_basePlace w)).toRingHom

theorem completionExtension_inclusion (x : RatFunc k) :
    completionExtension w (inclusion (basePlace w) x) =
      algebraMap L w.adicCompletion (algebraMap (RatFunc k) L x) := by
  change w.kw_ffgc_adicCompletionComap (RatFunc k) (rationalCompletion _ _ _) = _
  rw [rationalCompletion_inclusion]
  exact (w.adicCompletionComap_algebraMap_algebraMap (RatFunc k) x).symm

end
end Fpt.MilneConstant
