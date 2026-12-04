import Fpt.References.MilneTate.CupSplitKummerFunctions
import Fpt.References.MilneTate.WeilTwo

/-! Evaluation of the square-root functions on elliptic points and
the translation law on the whole two-torsion subgroup. -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Fpt.MilneLocalEuler
noncomputable section
variable {K : Type*} [Field K]

theorem model_swap (r s t : K) : model r s t = model s r t := by ext <;> dsimp only [model] <;> ring
theorem model_cycle (r s t : K) : model r s t = model t r s := by ext <;> dsimp only [model] <;> ring
theorem model_map {L : Type*} [Field L] (j : K →+* L) (r s t : K) :
    (model r s t).map j = model (j r) (j s) (j t) := by ext <;> simp [model]

def xValue (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x

def rootValue (W : WeierstrassCurve K) (r s t : K) : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => halfRoot r s t x y

variable [DecidableEq K] [NeZero (2:K)] {r s t : K} {W : WeierstrassCurve K}

private theorem ordinate_ne {x y : K} (hw : W=model r s t) (hy : y ≠ 0) : y ≠ W.toAffine.negY x y := by
  subst W
  intro he
  change y = -y-0*x-0 at he
  exact (mul_ne_zero (NeZero.ne (2:K)) hy) (by linear_combination he)

theorem rootValue_double_sq (hw : W=model r s t) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hy : y ≠ 0) : (rootValue W r s t (.some x y h))^2 = xValue W (2 • .some x y h) - r := by
  rw [two_nsmul, Point.add_of_Y_ne (ordinate_ne hw hy)]
  subst W
  exact halfRoot_sq h.1 hy

def rootTorsion (hw : W=model r s t) (hr : W.toAffine.Nonsingular r 0) :
    torsionTwo W.toAffine.Point := ⟨.some r 0 hr, by
  change 2 • Point.some r 0 hr = 0
  rw [two_nsmul]
  apply Point.add_of_Y_eq rfl
  subst W
  change (0:K) = -0 - 0*r-0
  simp⟩

theorem root_sum (hw : W=model r s t) (hst : s ≠ t)
    (hr : W.toAffine.Nonsingular r 0) (hs : W.toAffine.Nonsingular s 0) (ht : W.toAffine.Nonsingular t 0) :
    Point.some s 0 hs + Point.some t 0 ht = Point.some r 0 hr := by
  rw [Point.add_of_X_ne hst]
  apply (Point.some.injEq ..).mpr
  subst W
  simp only [slope_of_X_ne hst,sub_self,zero_div,addX,addY,negY,negAddY,model]
  constructor <;> ring

/-- Every geometric point killed by doubling is the origin or one of
the three affine branch points. -/
theorem torsion_cases (hw : W=model r s t) (hr : W.toAffine.Nonsingular r 0)
    (hs : W.toAffine.Nonsingular s 0) (ht : W.toAffine.Nonsingular t 0) (v : torsionTwo W.toAffine.Point) :
    v.val=0 ∨ v.val=.some r 0 hr ∨ v.val=.some s 0 hs ∨ v.val=.some t 0 ht := by
  obtain ⟨P,hP⟩ := v
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    have h2 : Point.some x y h + Point.some x y h=0 := by
      change 2 • Point.some x y h=0 at hP
      simpa only [two_nsmul] using hP
    have hy : y=0 := by
      by_contra hn
      rw [Point.add_of_Y_ne (ordinate_ne hw hn)] at h2
      exact Point.some_ne_zero _ h2
    subst y
    have eq := h.1
    rw [hw] at eq
    have roots := equation.mp eq
    simp only [zero_pow (by decide : (2:ℕ)≠0), eq_comm (a:=(0:K)), mul_eq_zero,sub_eq_zero] at roots
    rcases roots with (rfl | rfl) | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem rootValue_translate (hw : W=model r s t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : W.toAffine.Nonsingular r 0) (hs : W.toAffine.Nonsingular s 0) (ht : W.toAffine.Nonsingular t 0)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) (v : torsionTwo W.toAffine.Point) :
    rootValue W r s t (.some x y h + v.val) =
      if v.val=0 ∨ v.val=.some r 0 hr then halfRoot r s t x y else -halfRoot r s t x y := by
  have eq := h.1
  rw [hw] at eq
  have hn := equation.mp eq
  have ns : y^2 ≠ 0 := pow_ne_zero _ hy
  have nz := hn ▸ ns
  have xr : x≠r := fun e => nz (by rw [e,sub_self,zero_mul,zero_mul])
  have xs : x≠s := fun e => nz (by rw [e,sub_self,mul_zero,zero_mul])
  have xt : x≠t := fun e => nz (by rw [e,sub_self,mul_zero])
  rcases torsion_cases hw hr hs ht v with hv | hv | hv | hv
  · rw [hv,add_zero,if_pos (Or.inl rfl)]; rfl
  · rw [hv,if_pos (Or.inr rfl),Point.add_of_X_ne xr]
    subst W
    exact halfRoot_translate_same h.1 xr hy hrs hrt
  · have ne : ¬(Point.some s 0 hs=0 ∨ Point.some s 0 hs=.some r 0 hr) := by
      simp [Point.some_ne_zero,Point.some.injEq,Ne.symm hrs]
    rw [hv,if_neg ne,Point.add_of_X_ne xs]
    have w := hw.trans (model_swap r s t)
    change halfRoot r s t (W.toAffine.addX x s _) (W.toAffine.addY x s y _) = _
    rw [w]
    exact halfRoot_translate_other (w ▸ h.1) xs hy (Ne.symm hrs) hst
  · have ne : ¬(Point.some t 0 ht=0 ∨ Point.some t 0 ht=.some r 0 hr) := by
      simp [Point.some_ne_zero,Point.some.injEq,Ne.symm hrt]
    rw [hv,if_neg ne,Point.add_of_X_ne xt]
    have w := hw.trans (model_cycle r s t)
    change halfRoot r s t (W.toAffine.addX x t _) (W.toAffine.addY x t y _) = _
    rw [w]
    have z := halfRoot_translate_other (w ▸ h.1) xt hy (Ne.symm hrt) (Ne.symm hst)
    simpa only [halfRoot,mul_comm (r-t) (r-s)] using z

end
end Fpt.MilneTate.SplitKummer
