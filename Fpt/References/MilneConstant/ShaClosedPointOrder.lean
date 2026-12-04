import Fpt.References.MilneConstant.ShaExtDivisorFunctions
import Nyll.AlgebraicCurves.Divisors.Maps.Maps
import Nyll.AlgebraicCurves.Places.Rational.Basic
import TauCeti.RingTheory.Valuation.Discrete.Order
import Mathlib.FieldTheory.Finite.Basic

/-! The divisor on the geometric curve can be tested using arithmetic places after
restricting the discrete valuation of each closed point to a finite field of definition. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme IsDedekindDomain
universe u
variable {k κ : Type u} [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
  (C : Scheme.{u}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
  [curve : IsCurve (C ↘ Spec (.of κ))] [smooth : SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
  [Algebra k C.functionField]

include smooth in
/-- Every closed geometric point defines an arithmetic place over the finite constants
whose normalized order equals the scheme-theoretic order of vanishing on functions. -/
theorem exists_place_realizing_order (P : closedPoints C) :
    ∃ w : AlgebraicCurve.Place k C.functionField, ∀ b : C.functionFieldˣ, w.ord (b:C.functionField) =
      C.ord (b:C.functionField) P := by
  let R := C.presheaf.stalk P.1
  have codim := Scheme.coheight_eq_one_of_isClosed (C ↘ Spec (.of κ)) P.2
  let : IsDiscreteValuationRing R := Scheme.isDiscreteValuationRing_stalk_of_coheight_eq_one
    (C ↘ Spec (.of κ)) codim
  let p := IsDiscreteValuationRing.maximalIdeal R
  let v := p.valuation C.functionField
  let w : AlgebraicCurve.Place k C.functionField := {
    toValuationSubring := v.valuationSubring
    algebraMap_mem' := fun a => by
      rw [Valuation.mem_valuationSubring_iff]
      let := Fintype.ofFinite k
      by_contra! h
      have fixed := congrArg (fun x : k => v (algebraMap k C.functionField x)) (FiniteField.pow_card a)
      simp only [map_pow] at fixed
      exact (lt_self_pow₀ h Fintype.one_lt_card).ne' fixed
    ne_top' := by
      simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
      infer_instance
    isPrincipalIdealRing' := AlgebraicCurve.Place.isPrincipalIdealRing_valuationSubring p }
  have veq : v = w.adicValuation := Valuation.eq_of_isEquiv_of_surjective
    (p.valuation_surjective C.functionField) (w.heightOneSpectrum.valuation_surjective C.functionField)
    (w.isEquiv_adicValuation_of_valuationSubring_eq rfl)
  refine ⟨w, fun b => ?_⟩
  rw [Scheme.ord_eq_unzero_ordHom codim b.ne_zero, WithZero.toAdd_unzero_eq_log]
  change -WithZero.log (w.adicValuation (b:C.functionField)) =
    WithZero.log (Ring.ordFrac R (b:C.functionField))
  rw [Ring.ordFrac_eq_valuation_inv, WithZero.log_inv, ← veq]

variable {D : Type u} [Field D] [Algebra k D] [Algebra D C.functionField]
  [IsScalarTower k D C.functionField] [Algebra.IsIntegral D C.functionField]

include smooth curve in
/-- Divisibility at every place of a finite field of definition suffices on the entire
geometric curve, with the ramification index accounted for by restriction of places. -/
theorem divisibleDivisor_of_arithmetic_orders (m : ℕ) (a : Dˣ)
    (everywhere : ∀ w : AlgebraicCurve.Place k D, (m:ℤ) ∣ w.ord (a:D)) :
    Additive.ofMul (Units.map (algebraMap D C.functionField).toMonoidHom a) ∈
      DivisorClasses.divisibleDivisor C.div m := by
  rw [mem_divisibleDivisor_iff_valuation]
  intro P
  obtain ⟨w, hw⟩ := exists_place_realizing_order (k:=k) (κ:=κ) C P
  rw [← hw]
  change (m:ℤ) ∣ w.ord (algebraMap D C.functionField (a:D))
  rw [w.ord_restrict]
  exact dvd_mul_of_dvd_right (everywhere (w.restrict D)) _

end
end Fpt.MilneConstant.ShaExt
