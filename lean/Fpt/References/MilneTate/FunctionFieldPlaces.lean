import Fpt.Section03.General.CompletedPlace
import Nyll.AlgebraicCurves.Places.Rational.Classification

/-! Compare the places used in Fpt with the valuation-ring places used
in function-field class field theory. The comparison includes infinity
and identifies the two embeddings of the rational function field in
each completion. -/
namespace Fpt.MilneTate
open Fpt.CompletedPlace AlgebraicCurve
noncomputable section
attribute [local instance] Classical.decEq
variable (k : Type) [Field k]

/-- Every closed point, including infinity, as a valuation-ring place. -/
def curvePlace : Fpt.Place k → AlgebraicCurve.Place k (RatFunc k)
  | none => RationalFunctionField.placeInfty k
  | some w => AlgebraicCurve.Place.ofHeightOneSpectrum w

theorem curvePlace_bijective : Function.Bijective (curvePlace k) := by
  constructor
  · intro p q eqn
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some w => exact False.elim (RationalFunctionField.placeInfty_ne_ofHeightOneSpectrum k w eqn)
    | some v =>
      cases q with
      | none => exact False.elim (RationalFunctionField.placeInfty_ne_ofHeightOneSpectrum k v eqn.symm)
      | some w => exact congrArg some (AlgebraicCurve.Place.ofHeightOneSpectrum_injective eqn)
  · intro w
    rcases RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty w with ⟨v,hv⟩ | hinf
    · exact ⟨some v,hv.symm⟩
    · exact ⟨none,hinf.symm⟩

def curvePlaceEquiv : Fpt.Place k ≃ AlgebraicCurve.Place k (RatFunc k) :=
  Equiv.ofBijective (curvePlace k) (curvePlace_bijective k)

theorem curvePlace_valuation (p : Fpt.Place k) :
    p.val.IsEquiv (curvePlace k p).adicValuation := by
  cases p with
  | none => exact (RationalFunctionField.placeInfty k).isEquiv_adicValuation_of_valuationSubring_eq rfl
  | some w => exact AlgebraicCurve.Place.isEquiv_adicValuation_ofHeightOneSpectrum w

/-- The two completions identify by the identity on the dense rational
function field. -/
def curvePlaceCompletion (p : Fpt.Place k) :
    FieldAt p ≃+* (curvePlace k p).adicValuation.Completion :=
  UniformSpace.Completion.mapRingEquiv (WithVal.congr _ _ (.refl _))
    (curvePlace_valuation k p).uniformContinuous_congr.continuous
    (curvePlace_valuation k p).symm.uniformContinuous_congr.continuous

theorem curvePlaceCompletion_inclusion (p : Fpt.Place k) (x : RatFunc k) :
    curvePlaceCompletion k p (inclusion p x) =
      (WithVal.toVal (curvePlace k p).adicValuation x : (curvePlace k p).adicValuation.Completion) := by
  apply UniformSpace.Completion.mapRingHom_coe
  exact (curvePlace_valuation k p).uniformContinuous_congr.continuous

end
end Fpt.MilneTate
