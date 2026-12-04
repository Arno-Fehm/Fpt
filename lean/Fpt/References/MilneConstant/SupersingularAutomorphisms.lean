import Fpt.References.MilneConstant.ModelChangePoints
import Fpt.Section03.CharThree.Isotrivial

/-! Automorphisms of the constant curve `y² = x³ - x` and their action on its
points of order two. The coordinate translation is defined over the prime
field, and the change of scale is defined over a field containing a square
root of `-1`. -/
namespace Fpt.MilneConstant.Supersingular
open Fpt.CharThree WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3]

local instance : (constantModel K).IsElliptic := shortModel_elliptic one_ne_zero
abbrev E (K : Type) [Field K] := (constantModel K).toAffine.Point

def coordinateChange (u : Kˣ) (r : K) : VariableChange K := ⟨u,r,0,0⟩

theorem fixes_model (u : Kˣ) (r : K) (hu : (u : K)^4 = 1) (hr : r^3 = r) :
    coordinateChange u r • constantModel K = constantModel K := by
  rw [variableChange_def]
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  ext <;> simp [coordinateChange, constantModel, shortModel, h3, hr,
    Units.val_inv_eq_inv_val, inv_pow, hu]

/-- The coordinate automorphism `(x,y) ↦ (u²x+r,u³y)` fixing infinity. -/
def coordinates (u : Kˣ) (r : K) (hu : (u : K)^4 = 1) (hr : r^3 = r) : E K ≃+ E K :=
  modelPoints _ (fixes_model u r hu hr)

theorem coordinates_some (u : Kˣ) (r : K) (hu : (u : K)^4 = 1) (hr : r^3 = r)
    {x y : K} (h : (constantModel K).toAffine.Nonsingular x y) :
    ∃ h', coordinates u r hu hr (.some x y h) = .some ((u : K)^2*x+r) ((u : K)^3*y) h' := by
  simpa [coordinates, coordinateChange] using modelPoints_some (coordinateChange u r) (fixes_model u r hu hr) h

def cycle : E K ≃+ E K := coordinates 1 1 (by simp) (by simp)

variable (i : Kˣ) (hi : (i : K)^2 = -1)

omit [CharP K 3] in
include hi in
private theorem fourth : (i : K)^4 = 1 := by
  rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, hi]; norm_num

def reflection : E K ≃+ E K := coordinates i 0 (fourth i hi) (by simp)

/-- On the affine two-torsion the translation cycles `0,1,-1`, and the
change of scale fixes `0` and exchanges `1,-1`. -/
theorem cycle_some {x y : K} (h : (constantModel K).toAffine.Nonsingular x y) :
    ∃ h', cycle (.some x y h) = .some (x+1) y h' := by
  simpa [cycle] using coordinates_some (1 : Kˣ) 1 (by simp) (by simp) h

theorem reflection_some {x y : K} (h : (constantModel K).toAffine.Nonsingular x y) :
    ∃ h', reflection i hi (.some x y h) = .some (-x) (-(i : K)*y) h' := by
  have cube : (i : K)^3 = -(i : K) := by rw [pow_succ, hi, neg_one_mul]
  simpa [reflection, hi, cube] using coordinates_some i 0 (fourth i hi) (by simp) h

private theorem root_nonsingular (x : K) (hx : x^3=x) : (constantModel K).toAffine.Nonsingular x 0 := by
  apply (constantModel K).toAffine.equation_iff_nonsingular.mp
  apply ((constantModel K).toAffine.equation_iff _ _).mpr
  simp [constantModel, shortModel, hx]

def rootPoint (x : K) (hx : x^3=x) : E K := .some x 0 (root_nonsingular x hx)

theorem rootPoint_two (x : K) (hx : x^3=x) : (2:ℕ) • rootPoint x hx = 0 := by
  rw [two_nsmul]; exact Point.add_self_of_Y_eq (by simp [negY, constantModel, shortModel])

theorem rootPoint_inj {x y : K} {hx : x^3=x} {hy : y^3=y} : rootPoint x hx = rootPoint y hy ↔ x=y := by
  simp [rootPoint, Point.some.injEq]

theorem rootPoint_ne_zero (x : K) (hx : x^3=x) : rootPoint x hx ≠ 0 := Point.some_ne_zero _

theorem cycle_root (x : K) (hx : x^3=x) (h' : (x+1)^3=x+1) :
    cycle (rootPoint x hx) = rootPoint (x+1) h' := (cycle_some _).choose_spec

theorem reflection_root (x : K) (hx : x^3=x) (h' : (-x)^3=-x) :
    reflection i hi (rootPoint x hx) = rootPoint (-x) h' := by
  obtain ⟨_,e⟩ := reflection_some i hi (root_nonsingular x hx)
  simpa [rootPoint] using e

end
end Fpt.MilneConstant.Supersingular
