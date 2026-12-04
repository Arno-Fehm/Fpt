import Fpt.References.PoonenStoll.OriginFunctionField
import Fpt.Section03.CharThree.Isotrivial

/-! Pullback of chord functions under translation, in affine coordinates.
The generic point always has x-coordinate different from any scalar, so the
secant addition formula applies even for translation by a torsion point. -/

namespace Fpt.PoonenStoll.EllipticFunction
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

section Coordinates
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "F" => W.toAffine.FunctionField
local notation "i" => algebraMap K F
local notation "V" => (W.toAffine⁄F)

theorem xCoord_ne_constant (r : K) : xCoord W ≠ i r := by
  intro e
  exact transcendental_xCoord W (e ▸ isAlgebraic_algebraMap r)

/-- Both coordinates of the translated generic point. -/
theorem translateFunction_coordinates {r s : K} (h : W.toAffine.Nonsingular r s) :
    let m := (yCoord W - i s) / (xCoord W - i r)
    translateFunction W (.some r s h) (xCoord W) = (V).addX (xCoord W) (i r) m ∧
      translateFunction W (.some r s h) (yCoord W) =
        (V).addY (xCoord W) (i r) (yCoord W) m := by
  have e := translateFunction_genericPoint W (.some r s h)
  change Point.some _ _ _ = Point.some (xCoord W) (yCoord W) _ + Point.some (i r) (i s) _ at e
  replace e := e.trans (Point.add_of_X_ne (W := V) (xCoord_ne_constant W r))
  have ea := Point.some.inj e
  change (_ = (V).addX _ _ ((V).slope (xCoord W) (i r) (yCoord W) (i s))) ∧
    (_ = (V).addY _ _ _ ((V).slope (xCoord W) (i r) (yCoord W) (i s))) at ea
  rwa [Affine.slope_of_X_ne (xCoord_ne_constant W r)] at ea

end Coordinates

section Short
variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "F" => Affine.FunctionField (shortModel a b)
local notation "i" => algebraMap K F

private theorem short_curve {x y : K} (h : (W).toAffine.Nonsingular x y) :
    (i y)^2 = (i x)^3 - i a * i x + i b := by
  have e : y^2 = x^3 - a*x + b := by
    simpa [shortModel, sub_eq_add_neg] using ((W).toAffine.equation_iff x y).mp h.1
  simpa only [map_pow, map_add, map_sub, map_mul] using congrArg i e

private theorem short_generic :
    (yCoord W)^2 = (xCoord W)^3 - i a * xCoord W + i b := by
  have e := (((W).toAffine⁄F).equation_iff _ _).mp (genericEquation W)
  change (yCoord W)^2 + i 0*xCoord W*yCoord W + i 0*yCoord W =
    (xCoord W)^3 + i 0*(xCoord W)^2 + i (-a)*xCoord W + i b at e
  simpa only [map_zero, zero_mul, add_zero, map_neg, neg_mul, sub_eq_add_neg] using e

/-- Polynomial identity for the two secants through a translating point
and a pair of opposite points. -/
private theorem secant_product {E : Type*} [Field E] (a b x y r s p q : E)
    (hxy : y^2 = x^3 - a*x + b) (hrs : s^2 = r^3 - a*r + b)
    (hpq : q^2 = p^3 - a*p + b) :
    ((y-s)^2 - (x+r+p)*(x-r)^2)*(x-p)*(p-r) +
      ((p-r)*(y-s) - (q-s)*(x-r))*((p-r)*(y-s) - (-q-s)*(x-r)) = 0 := by
  linear_combination (x-r)*(p-r)*hxy - (x-r)^2*hpq + (x-r)*(x-p)*hrs

/-- Translate a vertical chord by any affine point with different
x-coordinate. The numerator is a product of the two secants through the
translating point and the two points of the vertical chord. -/
theorem translate_vertical_secants {r s p q : K} (ht : (W).toAffine.Nonsingular r s)
    (hP : (W).toAffine.Nonsingular p q) (hne : p ≠ r) :
    let X := xCoord W
    let Y := yCoord W
    let plus := Y-i s-(i q-i s)/(i p-i r)*(X-i r)
    let minus := Y-i s-(-i q-i s)/(i p-i r)*(X-i r)
    translateFunction W (.some r s ht) (X - i p) =
      (i r-i p)*(plus*minus)/((X-i r)^2*(X-i p)) := by
  dsimp only
  rw [map_sub, AlgHom.commutes, (translateFunction_coordinates W ht).1]
  change _ ^ 2 + i 0 * _ - i 0 - _ - _ - _ = _
  simp only [map_zero, zero_mul, add_zero, sub_zero]
  have hpr : i p - i r ≠ 0 := sub_ne_zero.mpr (fun e => hne ((algebraMap K F).injective e))
  have h := secant_product (i a) (i b) (xCoord W) (yCoord W) (i r) (i s) (i p) (i q)
    short_generic (short_curve ht) (short_curve hP)
  field_simp [hpr, sub_ne_zero.mpr (xCoord_ne_constant W r), sub_ne_zero.mpr (xCoord_ne_constant W p)]
  linear_combination (i p-i r)*h

/-- For the characteristic-three model of the manuscript and a point
$(r,0)$ of order two, the translated x-coordinate is $r-a/(x-r)$. -/
theorem translate_x_twoTorsion {r : K} (h : (W).toAffine.Nonsingular r 0) :
    translateFunction W (.some r 0 h) (xCoord W) = i r - i a / (xCoord W - i r) := by
  have hroot := ((W).toAffine.equation_iff r 0).mp h.1
  have root : r ^ 3 - a*r + b = 0 := by
    simpa [shortModel, sub_eq_add_neg] using hroot.symm
  have root' := congrArg i root
  simp only [map_add, map_sub, map_pow, map_mul, map_zero] at root'
  have curve := short_generic (a := a) (b := b)
  have h3 : (3 : F) = 0 := by
    have hc : (3 : K) = 0 := CharP.cast_eq_zero K 3
    rw [← map_ofNat i 3, hc, map_zero]
  have calcX := (translateFunction_coordinates W h).1
  rw [calcX]
  change _ ^ 2 + i 0 * _ - i 0 - _ - _ = _
  simp only [map_zero, zero_mul, add_zero, sub_zero]
  field_simp [sub_ne_zero.mpr (xCoord_ne_constant W r)]
  linear_combination curve + root' + (i r)^2*(xCoord W-i r)*h3

/-- The pullback of a vertical chord with x-intercept distinct from the
translating point is a scalar times the ratio of two vertical lines. -/
theorem translate_vertical_twoTorsion {r : K} (h : (W).toAffine.Nonsingular r 0)
    (c : K) (hc : r ≠ c) :
    translateFunction W (.some r 0 h) (xCoord W - i c) =
      i (r-c) * ((xCoord W - i (r - a / (c-r))) / (xCoord W-i r)) := by
  rw [map_sub, AlgHom.commutes, translate_x_twoTorsion h]
  simp only [map_sub, map_div₀]
  have hrc : i c - i r ≠ 0 := sub_ne_zero.mpr (fun e => hc ((algebraMap K F).injective e.symm))
  field_simp [hrc, sub_ne_zero.mpr (xCoord_ne_constant W r)]
  ring

theorem translate_vertical_at_twoTorsion {r : K} (h : (W).toAffine.Nonsingular r 0) :
    translateFunction W (.some r 0 h) (xCoord W - i r) = -i a / (xCoord W-i r) := by
  rw [map_sub, AlgHom.commutes, translate_x_twoTorsion h, neg_div]
  abel

end Short
end
end Fpt.PoonenStoll.EllipticFunction
