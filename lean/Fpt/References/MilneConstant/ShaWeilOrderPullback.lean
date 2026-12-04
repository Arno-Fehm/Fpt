import Fpt.References.MilneConstant.ShaClosedPointOrder
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.TorsorResidue

/-! Compare the function-field divisor of a Weil function with the
divisor on a smooth geometric curve to which it is pulled back. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme IsDedekindDomain
open Fpt.MilneConstant.ShaExt
noncomputable section
universe u
variable {κ L : Type u} [Field κ] [IsAlgClosed κ] [Field L] [Algebra κ L]
  (C : Scheme.{u}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
  [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
  [Algebra κ C.functionField]

theorem exists_geometric_place_realizing_order
    (constants : algebraMap κ C.functionField = (C ↘ Spec (.of κ)).functionFieldConstants)
    (P : closedPoints C) :
    ∃ w : AlgebraicCurve.Place κ C.functionField, ∀ b : C.functionFieldˣ,
      w.ord (b:C.functionField) = C.ord (b:C.functionField) P := by
  let R := C.presheaf.stalk P.val
  have : Nonempty (⊤ : C.Opens) := ⟨⟨P.val, trivial⟩⟩
  have codim := Scheme.coheight_eq_one_of_isClosed (C ↘ Spec (.of κ)) P.property
  have : IsDiscreteValuationRing R := Scheme.isDiscreteValuationRing_stalk_of_coheight_eq_one
    (C ↘ Spec (.of κ)) codim
  let p := IsDiscreteValuationRing.maximalIdeal R
  let v := p.valuation C.functionField
  let w : AlgebraicCurve.Place κ C.functionField := {
    toValuationSubring := v.valuationSubring
    algebraMap_mem' := fun a => by
      let s := (C ↘ Spec (.of κ)).appTop ((Scheme.ΓSpecIso (.of κ)).inv a)
      have eq : algebraMap R C.functionField (C.presheaf.germ ⊤ P.val trivial s) =
          algebraMap κ C.functionField a := by
        exact (C.algebraMap_germ_eq_germToFunctionField (U:=⊤) (x:=P.val) trivial s).trans
          (DFunLike.congr_fun constants a).symm
      rw [← eq, Valuation.mem_valuationSubring_iff]
      exact p.valuation_le_one _
    ne_top' := by
      simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
      infer_instance
    isPrincipalIdealRing' := AlgebraicCurve.Place.isPrincipalIdealRing_valuationSubring p }
  have eq : v = w.adicValuation := Valuation.eq_of_isEquiv_of_surjective
    (p.valuation_surjective C.functionField) (w.heightOneSpectrum.valuation_surjective C.functionField)
    (w.isEquiv_adicValuation_of_valuationSubring_eq rfl)
  refine ⟨w, fun b => ?_⟩
  rw [Scheme.ord_eq_unzero_ordHom codim b.ne_zero, WithZero.toAdd_unzero_eq_log]
  change -WithZero.log (w.adicValuation (b:C.functionField)) = WithZero.log (Ring.ordFrac R (b:C.functionField))
  rw [Ring.ordFrac_eq_valuation_inv, WithZero.log_inv, ← eq]

def tauPlace (v : AlgebraicCurve.Place κ L) : TauCeti.Place κ L :=
  ⟨v.adicValuation, v.heightOneSpectrum.valuation_surjective L, v.adicValuation_isTrivialOn⟩

theorem divisible_pullback_of_principal_multiple [Algebra L C.functionField]
    [IsScalarTower κ L C.functionField] [Algebra.IsIntegral L C.functionField]
    (constants : algebraMap κ C.functionField = (C ↘ Spec (.of κ)).functionFieldConstants)
    (hL : TauCeti.IsFunctionField κ L) (N : ℕ) (f : Lˣ) (D : TauCeti.Divisor κ L)
    (hf : TauCeti.Divisor.principal hL f = (N:ℤ) • D) :
    Additive.ofMul (Units.map (algebraMap L C.functionField).toMonoidHom f) ∈
      DivisorClasses.divisibleDivisor C.div N := by
  rw [mem_divisibleDivisor_iff_valuation]
  intro P
  obtain ⟨w, hw⟩ := exists_geometric_place_realizing_order C constants P
  rw [← hw]
  change (N:ℤ) ∣ w.ord (algebraMap L C.functionField (f:L))
  rw [w.ord_restrict]
  apply dvd_mul_of_dvd_right
  let v := tauPlace (w.restrict L)
  have coeff := congrArg (fun d : TauCeti.Divisor κ L => d.coeff v) hf
  simp only [TauCeti.Divisor.coeff_principal, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul] at coeff
  exact ⟨D.coeff v, coeff⟩

end
end Fpt.MilneConstant.ShaTate
