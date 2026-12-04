import Fpt.References.MilneTate.BrauerLocal.PlaceValuation
import Fpt.References.MilneTate.FunctionFieldPlaces
import TauCeti.NumberTheory.LocalField.NormalizedValuation

/-! The integer in the local invariant formula is the order in the
principal divisor on the projective line, with the same sign at infinity. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.CompletedPlace TauCeti
noncomputable section
variable {k : Type} [Field k] [Finite k] (p : Place k)
local instance : ValuativeRel (FieldAt p) := placeValuativeRel p
local instance : IsNonarchimedeanLocalField (FieldAt p) := placeIsLocalField p

theorem normalizedValuation_place (a : (FieldAt p)ˣ) :
    (normalizedValuation (FieldAt p) a).toAdd = -WithZero.log (Valued.v (a : FieldAt p)) := by
  let v : Valuation (FieldAt p) Γ := Valued.v
  letI : v.Compatible := .ofValuation v
  have eq := v.normalizedValuationWithZero_eq_inv_of_surjective (placeValuation_surjective p) (a : FieldAt p)
  rw [normalizedValuationWithZero_coe] at eq
  exact (congrArg WithZero.log eq).trans (WithZero.log_inv _)

private theorem rationalValuation_surjective : Function.Surjective p.val := by
  classical
  cases p with
  | some w => exact w.valuation_surjective (RatFunc k)
  | none =>
    intro y
    rcases GroupWithZero.eq_zero_or_unit y with (rfl | ⟨u, rfl⟩)
    · exact ⟨0, map_zero _⟩
    · refine ⟨(1 / RatFunc.X : RatFunc k) ^ (-WithZero.log u.val), ?_⟩
      change RatFunc.inftyValuation k _ = _
      simp [RatFunc.inftyValuation.X_inv k, WithZero.exp_log]

theorem normalizedValuation_inclusion (a : (RatFunc k)ˣ) :
    (normalizedValuation (FieldAt p) (Units.map (inclusion p).toMonoidHom a)).toAdd =
      (curvePlace k p).ord (a : RatFunc k) := by
  rw [normalizedValuation_place]
  change -WithZero.log (Valued.v (inclusion p (a : RatFunc k))) = _
  rw [value_inclusion]
  have eq := Valuation.eq_of_isEquiv_of_surjective (rationalValuation_surjective p)
    ((curvePlace k p).heightOneSpectrum.valuation_surjective (RatFunc k)) (curvePlace_valuation k p)
  exact congrArg (fun v : Valuation (RatFunc k) Γ => -WithZero.log (v a)) eq

end
end Fpt.MilneTate.BrauerLocal
