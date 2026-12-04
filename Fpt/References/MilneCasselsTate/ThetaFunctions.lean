import Fpt.References.PoonenStoll.ChordTranslation
import Fpt.References.PoonenStoll.OriginChordCoordinates
import Fpt.References.MilneTate.WeilTwo

/-! The level-two theta extension on the short elliptic model in
characteristic three. Its section at a nonzero branch point with
abscissa r is the function X-r. The central factor is -a on a repeated
branch point and r-s on two distinct branch points. -/

namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer
open Fpt.PoonenStoll.PrincipalDivisors Fpt.PoonenStoll.EllipticFunction
noncomputable section
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3] {a b : K}
local notation "W" => shortModel a b
local notation "F" => Affine.FunctionField (shortModel a b)
local notation "i" => algebraMap K F

/-- The origin has the constant section 1. -/
def sectionUnit (E : WeierstrassCurve K) : E.toAffine.Point → E.toAffine.FunctionFieldˣ
  | .zero => 1
  | .some r _ _ => vertical E.toAffine r

theorem ordinate_zero {r s : K} (h : (W).toAffine.Nonsingular r s)
    (ht : 2 • Point.some r s h = 0) : s = 0 := by
  have hd : Point.some r s h + Point.some r s h = 0 := by simpa only [two_nsmul] using ht
  have hn : s = (W).toAffine.negY r s := by
    by_contra hn
    rw [Point.add_self_of_Y_ne hn] at hd
    exact Point.some_ne_zero _ hd
  change s = -s-0*r-0 at hn
  have hc : (3:K) = 0 := CharP.cast_eq_zero K 3
  have h2 : (2:K) ≠ 0 := by
    rw [show (2:K) = -1 by linear_combination hc]
    exact neg_ne_zero.mpr one_ne_zero
  exact (mul_eq_zero.mp (show (2:K)*s=0 by linear_combination hn)).resolve_left h2

private theorem root_eq {r : K} (h : (W).toAffine.Nonsingular r 0) :
    r^3-a*r+b=0 := by
  simpa [shortModel, sub_eq_add_neg] using (((W).toAffine.equation_iff r 0).mp h.1).symm

theorem root_difference_sq {r s : K} (hr : (W).toAffine.Nonsingular r 0)
    (hs : (W).toAffine.Nonsingular s 0) (hne : r ≠ s) : (r-s)^2 = a := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (r-s)*((r-s)^2-a)=0 by
    linear_combination root_eq hr - root_eq hs - r*s*(r-s)*(CharP.cast_eq_zero K 3))).resolve_left
  exact sub_ne_zero.mpr hne

def factor (a : K) {E : WeierstrassCurve K} : E.toAffine.Point → E.toAffine.Point → K
  | .zero, _ => 1
  | .some _ _ _, .zero => 1
  | .some r _ _, .some s _ _ => if r=s then -a else r-s

theorem factor_ne_zero (ha : a ≠ 0) {E : WeierstrassCurve K} (P Q : E.toAffine.Point) : factor a P Q ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some r y hr =>
    cases Q with
    | zero => exact one_ne_zero
    | some s z hs =>
      change (if r=s then -a else r-s) ≠ 0
      split <;> rename_i h
      · exact neg_ne_zero.mpr ha
      · exact sub_ne_zero.mpr h

def factorUnit (ha : a ≠ 0) {E : WeierstrassCurve K} (P Q : E.toAffine.Point) : Kˣ :=
  Units.mk0 _ (factor_ne_zero ha P Q)

variable [(shortModel a b).IsElliptic]

private theorem distinct_translation {r s : K} (hr : (W).toAffine.Nonsingular r 0)
    (hs : (W).toAffine.Nonsingular s 0) (hne : r ≠ s) :
    (xCoord W-i r)*translateFunction W (.some r 0 hr) (xCoord W-i s) =
      i (r-s) * (xCoord W-i (-r-s)) := by
  rw [map_sub, AlgHom.commutes, translate_x_twoTorsion hr]
  have sq := congrArg i (root_difference_sq hr hs hne)
  simp only [map_pow,map_sub] at sq
  have three : (3:K)=0 := CharP.cast_eq_zero K 3
  have hc : (3:F)=0 := by rw [← map_ofNat i 3,three,map_zero]
  simp only [map_sub,map_neg]
  change (xCoord W-i r)*(i r-i a/(xCoord W-i r)-i s) = (i r-i s)*(xCoord W-(-i r-i s))
  rw [show i r-i a/(xCoord W-i r)-i s = (i r-i s)-i a/(xCoord W-i r) by ring, mul_sub]
  rw [mul_div_cancel₀ (i a) (sub_ne_zero.mpr (xCoord_ne_constant W r))]
  linear_combination sq - i r*(i r-i s)*hc

private theorem section_add_distinct {r s : K} (hr : (W).toAffine.Nonsingular r 0)
    (hs : (W).toAffine.Nonsingular s 0) (hne : r ≠ s) :
    (sectionUnit W (.some r 0 hr + .some s 0 hs) : F) = xCoord W-i (-r-s) := by
  rw [Point.add_of_X_ne hne]
  change (vertical (W).toAffine _).val = _
  rw [vertical_val, slope_of_X_ne hne]
  simp [addX, shortModel]

/-- Multiplication of the two section lifts differs from the lift of the
sum by the displayed scalar in the ground field. -/
theorem section_mul_translation (P Q : torsionTwo (W).toAffine.Point) :
    (sectionUnit W P.val : F) * translateFunction W P.val (sectionUnit W Q.val : F) =
      i (factor a P.val Q.val) * (sectionUnit W (P.val+Q.val) : F) := by
  obtain ⟨P,hP⟩ := P
  obtain ⟨Q,hQ⟩ := Q
  change (sectionUnit W P : F) * translateFunction W P (sectionUnit W Q : F) =
    i (factor a P Q) * (sectionUnit W (P+Q) : F)
  cases P with
  | zero =>
    change (1:F)*translateFunction W 0 _ = i 1 * (sectionUnit W (0+Q) : F)
    rw [map_one,one_mul,one_mul,zero_add,translateFunction_zero]
    rfl
  | some r y hr =>
    obtain rfl := ordinate_zero hr hP
    cases Q with
    | zero =>
      change _ * translateFunction W _ 1 = i 1 * (sectionUnit W (_+0) : F)
      simp
    | some s z hs =>
      obtain rfl := ordinate_zero hs hQ
      change (vertical (W).toAffine r).val * translateFunction W (.some r 0 hr) (vertical (W).toAffine s).val =
        i (if r=s then -a else r-s) * (sectionUnit W (.some r 0 hr + .some s 0 hs) : F)
      rw [vertical_val,vertical_val]
      by_cases h : r=s
      · subst s
        have ht : .some r 0 hr + Point.some r 0 hr = 0 := by
          simpa only [two_nsmul] using (show 2 • Point.some r 0 hr=0 from hP)
        rw [if_pos rfl,ht,translate_vertical_at_twoTorsion hr,map_neg]
        change _ = -(i a)*1
        field_simp [sub_ne_zero.mpr (xCoord_ne_constant W r)]
      · rw [if_neg h,section_add_distinct hr hs h]
        exact distinct_translation hr hs h

end
end Fpt.MilneCasselsTate.Theta
