import Fpt.References.MilneConstant.ShaWeilOrderPullback
import Nyll.AlgebraicCurves.Models.Construction.Basic

/-! The places in the function-field divisor of a Weil function are the
closed points of its proper smooth geometric model, with the same orders. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme IsDedekindDomain
noncomputable section
universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The normalized-valuation and valuation-ring descriptions of a place. -/
def geometricPlaceEquiv : AlgebraicCurve.Place k L ≃ TauCeti.Place k L where
  toFun := tauPlace
  invFun v := ⟨v.integers, v.algebraMap_mem_integers, v.integers_ne_top, inferInstance⟩
  left_inv v := AlgebraicCurve.Place.ext v.adicValuation_valuationSubring
  right_inv v := by
    apply TauCeti.Place.integers_injective
    exact (AlgebraicCurve.Place.adicValuation_valuationSubring
      (v := (⟨v.integers, v.algebraMap_mem_integers, v.integers_ne_top, inferInstance⟩ : AlgebraicCurve.Place k L)))

variable (M : AlgebraicCurve.CurveModel k L)

/-- Closed points are precisely the normalized function-field places. -/
def modelPlaceEquiv : closedPoints M.C ≃ TauCeti.Place k L :=
  M.placeEquiv.trans geometricPlaceEquiv

/-- The model's specified field isomorphism identifies the order in its
stalk at a closed point with the normalized order of the associated place. -/
theorem modelPlaceEquiv_ord [IsNoetherian M.C] (x : closedPoints M.C) (a : Lˣ) :
    (modelPlaceEquiv M x).ord (a:L) = M.C.ord (M.ffEquiv (a:L)) x.val := by
  let R := M.C.presheaf.stalk x.val
  have hx := Scheme.coheight_eq_one_of_isClosed M.toBase x.property
  letI : IsDiscreteValuationRing R := Scheme.isDiscreteValuationRing_stalk_of_coheight_eq_one M.toBase hx
  let p := IsDiscreteValuationRing.maximalIdeal R
  let v := (p.valuation M.C.functionField).comap M.ffEquiv.toRingHom
  have vs : Function.Surjective v := (p.valuation_surjective M.C.functionField).comp M.ffEquiv.surjective
  let w := M.placeOfPoint x
  have le : w.toValuationSubring ≤ v.valuationSubring := by
    intro t ht
    change t ∈ w.toValuationSubring.toSubring at ht
    rw [M.range_stalk_eq x |>.symm] at ht
    obtain ⟨c,rfl⟩ := ht
    change p.valuation M.C.functionField (M.ffEquiv (M.ffEquiv.symm _)) ≤ 1
    rw [M.ffEquiv.apply_symm_apply]
    exact p.valuation_le_one c
  have ve : v.valuationSubring = w.toValuationSubring := by
    apply Eq.symm
    exact w.toValuationSubring.eq_of_le_of_ne_top le
      (Valuation.valuationSubring_ne_top_of_surjective v vs)
  have eq : v = w.adicValuation := Valuation.eq_of_isEquiv_of_surjective vs (w.heightOneSpectrum.valuation_surjective L)
    (w.isEquiv_adicValuation_of_valuationSubring_eq ve)
  rw [Scheme.ord_eq_unzero_ordHom hx ((map_ne_zero_iff M.ffEquiv M.ffEquiv.injective).mpr a.ne_zero), WithZero.toAdd_unzero_eq_log]
  change -WithZero.log (w.adicValuation (a:L)) = WithZero.log (Ring.ordFrac R (M.ffEquiv (a:L)))
  rw [Ring.ordFrac_eq_valuation_inv,WithZero.log_inv,← eq]
  rfl

end
end Fpt.MilneConstant.ShaTate
