import Fpt.References.PoonenStoll.DivisorFunctions
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class

/-! Compatibility between point-supported divisors and place divisors in
the elliptic function field. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve.Affine IsDedekindDomain TauCeti TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors
noncomputable section
attribute [local instance] Classical.decEq

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]

/-- Replace each geometric point by its rational place. -/
def asPlaceDivisor : FreeAbelianGroup W.Point →+ TauCeti.Divisor K W.FunctionField :=
  FreeAbelianGroup.lift fun P => WeilDivisor.ofPoint (pointEquivDegreeOnePlace W P).val

@[simp] theorem asPlaceDivisor_of (P : W.Point) :
    asPlaceDivisor W (FreeAbelianGroup.of P) =
      WeilDivisor.ofPoint (pointEquivDegreeOnePlace W P).val :=
  FreeAbelianGroup.lift_apply_of _ _

variable [IsDedekindDomain W.CoordinateRing]

private theorem restrict_point (P : W.Point) :
    TauCeti.Divisor.restrict W.CoordinateRing
      (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W P).val) =
        WeilDivisor.fractionalIdealDivisor W.CoordinateRing W.FunctionField
          (Additive.ofMul (pointIdeal W P)) := by
  cases P with
  | zero =>
      rw [coe_pointEquivDegreeOnePlace_zero]
      have h := Set.ext_iff.mp W.setOf_exists_notMem_integers_eq_singleton_infinity
        (Place.infinity W)
      rw [TauCeti.Divisor.restrict_ofPoint_of_exists_notMem_integers (h.mpr rfl)]
      exact (map_zero (WeilDivisor.fractionalIdealDivisor W.CoordinateRing W.FunctionField)).symm
  | some x y h =>
      rw [coe_pointEquivDegreeOnePlace_some, TauCeti.Divisor.restrict_ofPoint_ofPrime,
        ← WeilDivisor.fractionalIdealDivisor_asIdeal (K := W.FunctionField)
          (CoordinateRing.pointPlace h.1)]
      congr 2
      apply Units.ext
      rw [Units.val_mk0, CoordinateRing.pointPlace_asIdeal]
      exact (CoordinateRing.XYIdeal'_eq h).symm

/-- The affine restriction of the place divisor is the Weil divisor of the
fractional ideal already used by the homogeneous-space construction. -/
theorem restrict_asPlaceDivisor (D : FreeAbelianGroup W.Point) :
    TauCeti.Divisor.restrict W.CoordinateRing (asPlaceDivisor W D) =
      WeilDivisor.fractionalIdealDivisor W.CoordinateRing W.FunctionField (divisorIdeal W D) := by
  have h : (TauCeti.Divisor.restrict W.CoordinateRing).comp (asPlaceDivisor W) =
      (WeilDivisor.fractionalIdealDivisor W.CoordinateRing W.FunctionField).comp
        (divisorIdeal W) := by
    apply FreeAbelianGroup.lift_ext
    intro P
    simpa only [AddMonoidHom.comp_apply, asPlaceDivisor_of, divisorIdeal,
      FreeAbelianGroup.lift_apply_of] using restrict_point W P
  exact DFunLike.congr_fun h D

/-- A function with the specified place divisor gives the required
generator of the homogeneous-space fractional ideal. -/
theorem divisorIdeal_eq_toPrincipalIdeal_of_placeDivisor
    {D : FreeAbelianGroup W.Point} {f : W.FunctionFieldˣ}
    (h : TauCeti.Divisor.principal W.isFunctionField f = asPlaceDivisor W D) :
    (divisorIdeal W D).toMul = toPrincipalIdeal W.CoordinateRing W.FunctionField f := by
  apply congrArg Additive.toMul
  change divisorIdeal W D = Additive.ofMul (toPrincipalIdeal W.CoordinateRing W.FunctionField f)
  apply WeilDivisor.fractionalIdealDivisor_injective W.CoordinateRing W.FunctionField
  rw [← restrict_asPlaceDivisor, ← h, TauCeti.Divisor.restrict_principal,
    WeilDivisor.fractionalIdealDivisor_toPrincipalIdeal]

/-- On degree-zero point divisors the affine ideal determines the entire
place divisor of a generator. -/
theorem principal_eq_asPlaceDivisor_of_ideal
    {D : FreeAbelianGroup W.Point} {f : W.FunctionFieldˣ}
    (degree : FreeAbelianGroup.lift (fun _ : W.Point => (1 : ℤ)) D = 0)
    (h : (divisorIdeal W D).toMul = toPrincipalIdeal W.CoordinateRing W.FunctionField f) :
    TauCeti.Divisor.principal W.isFunctionField f = asPlaceDivisor W D := by
  let e := TauCeti.Divisor.principal W.isFunctionField f - asPlaceDivisor W D
  have hres : TauCeti.Divisor.restrict W.CoordinateRing e = 0 := by
    rw [show e = _ from rfl, map_sub, TauCeti.Divisor.restrict_principal,
      restrict_asPlaceDivisor, ← WeilDivisor.fractionalIdealDivisor_toPrincipalIdeal]
    exact sub_eq_zero.mpr (congrArg
      (fun I => WeilDivisor.fractionalIdealDivisor W.CoordinateRing W.FunctionField
        (Additive.ofMul I)) h.symm)
  have mapDegree : TauCeti.Divisor.degree.comp (asPlaceDivisor W) =
      FreeAbelianGroup.lift (fun _ : W.Point => (1 : ℤ)) := by
    apply FreeAbelianGroup.lift_ext
    intro P
    simp only [AddMonoidHom.comp_apply, asPlaceDivisor_of, TauCeti.Divisor.degree_ofPoint,
      FreeAbelianGroup.lift_apply_of, (pointEquivDegreeOnePlace W P).property, Nat.cast_one]
  have hd : TauCeti.Divisor.degree e = 0 := by
    rw [show e = _ from rfl, map_sub, TauCeti.Divisor.degree_principal]
    change 0 - (TauCeti.Divisor.degree.comp (asPlaceDivisor W)) D = 0
    rw [mapDegree]
    simp [degree]
  have finiteCoeff (P : Place K W.FunctionField) (hP : P ≠ Place.infinity W) :
      e.coeff P = 0 := by
    have hr : P ∈ Set.range (Place.ofPrime K W.FunctionField
        (R := W.CoordinateRing)) := by
      have ha : P ∉ (Set.range (Place.ofPrime K W.FunctionField
          (R := W.CoordinateRing)))ᶜ := by
        rw [Place.compl_range_ofPrime K W.FunctionField W.CoordinateRing,
          W.setOf_exists_notMem_integers_eq_singleton_infinity]
        exact hP
      simpa only [Set.mem_compl_iff, not_not] using ha
    obtain ⟨p, rfl⟩ := hr
    rw [← TauCeti.Divisor.coeff_restrict, hres, WeilDivisor.coeff_zero]
  have hs : e = e.coeff (Place.infinity W) • WeilDivisor.ofPoint (Place.infinity W) := by
    apply WeilDivisor.ext
    intro P
    by_cases hP : P = Place.infinity W
    · subst P
      simp
    · rw [finiteCoeff P hP, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hP]
      simp
  have hzero : e.coeff (Place.infinity W) = 0 := by
    simpa [Place.degree_infinity] using (congrArg TauCeti.Divisor.degree hs).symm.trans hd
  exact sub_eq_zero.mp (by simpa [hzero] using hs)

end
end Fpt.PoonenStoll.PrincipalDivisors
