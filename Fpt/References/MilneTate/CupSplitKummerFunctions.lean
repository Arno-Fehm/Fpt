import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-! Square roots of the three split descent coordinates on the double
cover. For a curve with equation y²=(x−r)(x−s)(x−t), the square root
above x(2Q)−r changes sign under the translations by (s,0) and (t,0)
and remains fixed under (r,0). -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {K : Type*} [Field K]

def model (r s t : K) : WeierstrassCurve K := ⟨0,-(r+s+t),0,r*s+r*t+s*t,-r*s*t⟩

theorem equation {r s t x y : K} : (model r s t).toAffine.Equation x y ↔
    y^2 = (x-r)*(x-s)*(x-t) := by
  rw [equation_iff]
  change y^2+0*x*y+0*y = x^3+ -(r+s+t)*x^2+(r*s+r*t+s*t)*x+ -r*s*t ↔ _
  ring_nf

/-- The square-root function for the first of the three descent coordinates. -/
def halfRoot (r s t x y : K) : K := ((x-r)^2-(r-s)*(r-t))/(2*y)

theorem halfRoot_map {L : Type*} [Field L] (j : K →+* L) (r s t x y : K) :
    j (halfRoot r s t x y) = halfRoot (j r) (j s) (j t) (j x) (j y) := by
  simp [halfRoot]
  rw [map_ofNat j 2]

variable [DecidableEq K] [NeZero (2:K)]

private theorem ordinate_ne_neg {r s t x y : K} (hy : y ≠ 0) : y ≠ (model r s t).toAffine.negY x y := by
  intro he
  change y = -y-0*x-0 at he
  have h : (2:K)*y=0 := by linear_combination he
  exact (mul_ne_zero (NeZero.ne (2:K)) hy) h

theorem halfRoot_sq {r s t x y : K} (hc : (model r s t).toAffine.Equation x y) (hy : y ≠ 0) :
    (halfRoot r s t x y)^2 =
      (model r s t).toAffine.addX x x ((model r s t).toAffine.slope x x y y) - r := by
  have h := equation.mp hc
  rw [slope_of_Y_ne rfl (ordinate_ne_neg hy)]
  change (((x-r)^2-(r-s)*(r-t))/(2*y))^2 =
    ((3*x^2+2*(-(r+s+t))*x+(r*s+r*t+s*t)-0*y)/(y-(-y-0*x-0)))^2 +
    0* _ - (-(r+s+t)) - x - x - r
  simp only [zero_mul,sub_zero,add_zero,sub_neg_eq_add,← two_mul]
  field_simp [hy,NeZero.ne (2:K)]
  ring_nf at h ⊢
  linear_combination (8*x-4*(r+s+t)+4*r)*h

private theorem add_root_coordinates {r s t x y : K} (hc : (model r s t).toAffine.Equation x y)
    (hx : x ≠ r) :
    let m := (model r s t).toAffine.slope x r y 0
    (model r s t).toAffine.addX x r m = r+(r-s)*(r-t)/(x-r) ∧
    (model r s t).toAffine.addY x r y m = -(r-s)*(r-t)*y/(x-r)^2 := by
  have e := equation.mp hc
  dsimp only
  rw [slope_of_X_ne hx,sub_zero]
  have hX : (model r s t).toAffine.addX x r (y/(x-r)) = r+(r-s)*(r-t)/(x-r) := by
    change (y/(x-r))^2 + 0* _ - (-(r+s+t)) - x - r = _
    field_simp [sub_ne_zero.mpr hx]
    linear_combination e
  refine ⟨hX, ?_⟩
  unfold addY negAddY negY
  rw [hX]
  change -((y/(x-r))*(r+(r-s)*(r-t)/(x-r)-x)+y) - 0*_ - 0 = _
  field_simp [sub_ne_zero.mpr hx]
  ring

theorem halfRoot_translate_same {r s t x y : K} (hc : (model r s t).toAffine.Equation x y)
    (hx : x ≠ r) (hy : y ≠ 0) (hrs : r ≠ s) (hrt : r ≠ t) :
    let m := (model r s t).toAffine.slope x r y 0
    halfRoot r s t ((model r s t).toAffine.addX x r m) ((model r s t).toAffine.addY x r y m) =
      halfRoot r s t x y := by
  dsimp only
  rw [(add_root_coordinates hc hx).1,(add_root_coordinates hc hx).2]
  unfold halfRoot
  field_simp [sub_ne_zero.mpr hx,sub_ne_zero.mpr hrs,sub_ne_zero.mpr hrt,hy,NeZero.ne (2:K)]
  ring

theorem halfRoot_translate_other {r s t x y : K} (hc : (model s r t).toAffine.Equation x y)
    (hx : x ≠ s) (hy : y ≠ 0) (hsr : s ≠ r) (hst : s ≠ t) :
    let m := (model s r t).toAffine.slope x s y 0
    halfRoot r s t ((model s r t).toAffine.addX x s m) ((model s r t).toAffine.addY x s y m) =
      -halfRoot r s t x y := by
  dsimp only
  rw [(add_root_coordinates hc hx).1,(add_root_coordinates hc hx).2]
  unfold halfRoot
  field_simp [sub_ne_zero.mpr hx,sub_ne_zero.mpr hsr,sub_ne_zero.mpr hst,hy,NeZero.ne (2:K)]
  ring

end
end Fpt.MilneTate.SplitKummer
