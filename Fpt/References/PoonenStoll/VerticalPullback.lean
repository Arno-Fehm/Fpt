import Fpt.References.PoonenStoll.ChordIdeals
import Fpt.References.PoonenStoll.ChordTranslation
import Fpt.References.PoonenStoll.OriginVerticalReduction

/-! The fractional ideal of a translated vertical line on the short curve
in characteristic three. The two secants factor its numerator, accounting
for all zeros and poles, including coincidences among their support points. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open Fpt.CharThree Fpt.Kummer WeierstrassCurve WeierstrassCurve.Affine EllipticFunction
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] Classical.decEq
section General
variable {L : Type*} [Field L] (U : WeierstrassCurve.Affine L)
variable {H : Type*} [Group H] [TopologicalSpace H]
  [TopologicalSpace U.Point] [IsTopologicalAddGroup U.Point] [DistribMulAction H U.Point]
  (z : cocycles H U.Point)

/-- Reading a translated vertical divisor from its affine ideal. This also
accounts for the degree at infinity when a point in the displayed support
is the origin. -/
theorem functionOf_translated_vertical_of_ideal (T P : U.Point)
    (u : U.FunctionFieldˣ) (hu : toPrincipalIdeal U.CoordinateRing U.FunctionField u =
      pointIdeal U (P-T) * pointIdeal U (-P-T) /
        pointIdeal U (-T)^2) :
    (functionOfPrincipalDivisor U z
      (Divisor.pullbackPrincipal z T (Divisor.verticalDivisor z P))).toMul = QuotientGroup.mk u := by
  apply (functionClass_eq_mk U _ u).mpr
  change (divisorIdeal U (Divisor.pullbackTranslation z T
      (Divisor.point z P + Divisor.point z (-P) - Divisor.point z (P + -P) - Divisor.point z 0))).toMul = _
  simp only [map_sub, map_add, Divisor.pullbackTranslation_point, add_neg_cancel, zero_sub]
  change (divisorIdeal U (FreeAbelianGroup.of (P-T) + FreeAbelianGroup.of (-P-T)
    - FreeAbelianGroup.of (-T) - FreeAbelianGroup.of (-T))).toMul = _
  simp only [divisorIdeal, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
  change (pointIdeal U (P-T) * pointIdeal U (-P-T) /
    pointIdeal U (-T)) / pointIdeal U (-T) = _
  rw [div_div, ← pow_two, hu]


end General

variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "F" => Affine.FunctionField (shortModel a b)
local notation "R" => Affine.CoordinateRing (shortModel a b)
local notation "i" => algebraMap K F

/-- The ideal of the translated vertical function, away from the tangent
case. Its roots are P−T and −P−T, and it has a double pole at −T. -/
theorem translated_vertical_ideal {r s p q : K}
    (ht : (W).toAffine.Nonsingular r s) (hP : (W).toAffine.Nonsingular p q) (hne : p ≠ r) :
    let T := Point.some r s ht
    let P := Point.some p q hP
    toPrincipalIdeal R F (Units.map (translateFunction W T).toRingHom.toMonoidHom (vertical (W).toAffine p)) =
      pointIdeal (W).toAffine (P-T) * pointIdeal (W).toAffine (-P-T) /
        pointIdeal (W).toAffine (-T)^2 := by
  let T := Point.some r s ht
  let P := Point.some p q hP
  let mPlus := (W).toAffine.slope r p s q
  let mMinus := (W).toAffine.slope r p s ((W).toAffine.negY p q)
  let linePlus := line (W).toAffine (linePolynomial r s mPlus)
  let lineMinus := line (W).toAffine (linePolynomial r s mMinus)
  let f := linePlus * lineMinus / (vertical (W).toAffine r ^ 2 * vertical (W).toAffine p)
  have hrp : r-p ≠ 0 := sub_ne_zero.mpr hne.symm
  have hscalar : toPrincipalIdeal R F f =
      toPrincipalIdeal R F (Units.map (translateFunction W T).toRingHom.toMonoidHom (vertical (W).toAffine p)) := by
    apply (principalIdeal_eq_iff (W).toAffine _ _).mpr
    refine ⟨Units.mk0 (r-p) hrp, Units.ext ?_⟩
    simp only [f, Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    change i (r-p) * ((linePlus.val*lineMinus.val) / ((vertical (W).toAffine r).val^2 *
      (vertical (W).toAffine p).val)) = translateFunction W T (vertical (W).toAffine p).val
    rw [vertical_val, vertical_val]
    refine Eq.trans ?_ (translate_vertical_secants ht hP hne).symm
    have hplus : mPlus = (q-s)/(p-r) := by
      rw [show mPlus = (W).toAffine.slope r p s q from rfl, Affine.slope_of_X_ne hne.symm]
      exact (neg_div_neg_eq (s-q) (r-p)).symm.trans (by rw [neg_sub,neg_sub])
    have hminus : mMinus = (-q-s)/(p-r) := by
      change (W).toAffine.slope r p s ((W).toAffine.negY p q) = _
      rw [Affine.slope_of_X_ne hne.symm]
      have en : (W).toAffine.negY p q = -q := by simp [shortModel, Affine.negY]
      rw [en]
      exact (neg_div_neg_eq (s- -q) (r-p)).symm.trans (by rw [neg_sub,neg_sub])
    dsimp only [linePlus, lineMinus]
    rw [line_val, line_val, hplus, hminus, map_div₀, map_div₀]
    simp only [map_sub, map_neg]
    ring
  dsimp only
  rw [← hscalar]
  change toPrincipalIdeal R F (linePlus*lineMinus/(vertical (W).toAffine r^2*vertical (W).toAffine p)) = _
  rw [_root_.map_div, map_mul, map_mul, map_pow, vertical_ideal (W).toAffine ht, vertical_ideal (W).toAffine hP]
  have hp := line_ideal (W).toAffine ht hP (fun e => hne e.1.symm)
  have hm := line_ideal (W).toAffine ht ((nonsingular_neg p q).mpr hP) (fun e => hne e.1.symm)
  change toPrincipalIdeal R F linePlus = pointIdeal (W).toAffine T * pointIdeal (W).toAffine P *
    pointIdeal (W).toAffine (-(T+P)) at hp
  change toPrincipalIdeal R F lineMinus = pointIdeal (W).toAffine T * pointIdeal (W).toAffine (-P) *
    pointIdeal (W).toAffine (-(T+ -P)) at hm
  rw [hp, hm, show -(T+P) = -P-T by abel, show -(T+ -P) = P-T by abel]
  apply div_eq_div_iff_mul_eq_mul.mpr
  simp only [pow_two, T, P]
  ac_rfl

section Torsor
theorem functionOf_translated_vertical_of_x_ne {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace (W).toAffine.Point] [IsTopologicalAddGroup (W).toAffine.Point]
  [DistribMulAction Γ (W).toAffine.Point] (z : cocycles Γ (W).toAffine.Point)
    {r s p q : K}
    (ht : (W).toAffine.Nonsingular r s) (hP : (W).toAffine.Nonsingular p q) (hne : p ≠ r) :
    (functionOfPrincipalDivisor (W).toAffine z
      (Divisor.pullbackPrincipal z (.some r s ht) (Divisor.verticalDivisor z (.some p q hP)))).toMul =
      QuotientGroup.mk (Units.map (translateFunction W (.some r s ht)).toRingHom.toMonoidHom
        (vertical (W).toAffine p)) :=
  functionOf_translated_vertical_of_ideal (W).toAffine z _ _ _ (translated_vertical_ideal ht hP hne)

/-- In the tangent case at a point of order two, the vertical chord is
carried to the reciprocal of its own function, modulo a scalar. -/
theorem functionOf_translated_vertical_twoTorsion {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace (W).toAffine.Point] [IsTopologicalAddGroup (W).toAffine.Point]
  [DistribMulAction Γ (W).toAffine.Point] (z : cocycles Γ (W).toAffine.Point)
    {r : K} (h : (W).toAffine.Nonsingular r 0) :
    (functionOfPrincipalDivisor (W).toAffine z
      (Divisor.pullbackPrincipal z (.some r 0 h) (Divisor.verticalDivisor z (.some r 0 h)))).toMul =
      QuotientGroup.mk (Units.map (translateFunction W (.some r 0 h)).toRingHom.toMonoidHom
        (vertical (W).toAffine r)) := by
  let T := Point.some r 0 h
  have eT : -T = T := by
    change -Point.some r 0 h = Point.some r 0 h
    rw [Point.neg_some, Point.some.injEq]
    simp [shortModel, Affine.negY]
  have ha : a ≠ 0 := by
    intro e
    have hδ : (W).Δ ≠ 0 := by simpa only [(W).coe_Δ'] using (W).Δ'.ne_zero
    rw [shortModel_discriminant, e, zero_pow (by decide : 3 ≠ 0)] at hδ
    exact hδ rfl
  have hu : toPrincipalIdeal R F ((vertical (W).toAffine r)⁻¹) =
      toPrincipalIdeal R F (Units.map (translateFunction W T).toRingHom.toMonoidHom (vertical (W).toAffine r)) := by
    apply (principalIdeal_eq_iff (W).toAffine _ _).mpr
    refine ⟨Units.mk0 (-a) (neg_ne_zero.mpr ha), Units.ext ?_⟩
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    change i (-a) * ((vertical (W).toAffine r).val)⁻¹ = translateFunction W T (vertical (W).toAffine r).val
    rw [vertical_val, map_neg]
    exact (div_eq_mul_inv _ _).symm.trans (translate_vertical_at_twoTorsion h).symm
  apply functionOf_translated_vertical_of_ideal (W).toAffine z
  change toPrincipalIdeal R F (Units.map (translateFunction W T).toRingHom.toMonoidHom (vertical (W).toAffine r)) =
    pointIdeal (W).toAffine (T-T) * pointIdeal (W).toAffine (-T-T) / pointIdeal (W).toAffine (-T)^2
  rw [← hu, map_inv, vertical_ideal (W).toAffine h]
  change (pointIdeal (W).toAffine T * pointIdeal (W).toAffine (-T))⁻¹ = _
  rw [eT, sub_self]
  change _ = 1 * 1 / _
  simp [pow_two]

end Torsor
end
end Fpt.PoonenStoll.PrincipalDivisors
