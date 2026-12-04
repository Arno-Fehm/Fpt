import Fpt.Section03.CharThree.TwoTorsion
import Fpt.Section03.CharThree.QuarticSplitting

/-! The actual elliptic points of the double cover. On adjoining a square
root τ of the twist parameter t, the quartic is identified with its
Jacobian. Its involution has the form P ↦ (t,tτ)−P. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial WeierstrassCurve.Affine
variable {K : Type} [Field K] [CharP K 3]

private theorem char_three : (3 : K)=0 := CharP.cast_eq_zero K 3
private theorem char_three_two : (2 : K)= -1 := by linear_combination (char_three (K:=K))
private theorem char_three_four : (4 : K)=1 := by linear_combination (char_three (K:=K))
private theorem char_three_two_ne_zero : (2 : K)≠0 := by rw [char_three_two]; exact neg_ne_zero.mpr one_ne_zero

/-- The reciprocal quartic with twist parameter t. -/
def OnQuartic (a t z v : K) : Prop := v^2=t*(z^4+z^3+a)

/-- Abscissa of the elliptic point represented by an affine point (z,v). -/
def coverX (t τ z v : K) : K := t*(z-z^2)-τ*v

/-- Ordinate of the elliptic point represented by an affine point (z,v). -/
def coverY (t τ z v : K) : K := t*τ*z^3+t*(z+1)*v

private theorem coverX_formula {t τ : K} (hτ : τ^2=t) (ht : τ≠0) (z v : K) :
    coverX t τ z v=t*quarticToU z (v/τ) := by
  rw [coverX,quarticToU,char_three_two,←hτ]
  field_simp
  ring

private theorem coverY_formula {t τ : K} (hτ : τ^2=t) (ht : τ≠0) (z v : K) :
    coverY t τ z v=t*τ*quarticToV z (v/τ) := by
  rw [coverY,quarticToV,quarticToU,char_three_four,char_three_two,←hτ]
  field_simp
  ring

/-- Every elliptic affine point with abscissa different from t has a
preimage in the reciprocal quartic chart. -/
theorem exists_quartic_chart {a t τ x y : K} (ht : t≠0) (hτ : τ^2=t) (hx : x≠t)
    (h : y^2=x^3-t^2*a*x+t^3*a) :
    ∃ z v : K, OnQuartic a t z v ∧ coverX t τ z v=x ∧ coverY t τ z v=y := by
  have hτ₀ : τ≠0 := fun hz => ht (by rw [←hτ,hz,zero_pow (by decide : 2≠0)])
  let u := x/t
  let w := y/(t*τ)
  have hu : 4*u-1 ≠ 0 := by
    rw [char_three_four,one_mul]
    exact sub_ne_zero.mpr (fun he => hx (by simpa only [one_mul] using (div_eq_iff ht).1 he))
  have hw : w^2=u^3-4*a*u+a := by
    dsimp [w,u]
    rw [char_three_four,one_mul,div_pow,mul_pow,hτ]
    field_simp
    linear_combination h
  let z := cubicToZ u w
  let s := cubicToV u w
  have hs := cubic_to_quartic char_three_two_ne_zero hu hw
  have hinv := cubic_quartic_right_inverse char_three_two_ne_zero hu (v:=w)
  refine ⟨z,τ*s,?_,?_,?_⟩
  · change (τ*s)^2=t*_
    rw [mul_pow,hτ,show s^2=z^4+z^3+a from hs]
  · rw [coverX_formula hτ hτ₀,mul_div_cancel_left₀ _ hτ₀,show quarticToU z s=u from hinv.1]
    dsimp [u]
    field_simp
  · rw [coverY_formula hτ hτ₀,mul_div_cancel_left₀ _ hτ₀,show quarticToV z s=w from hinv.2]
    dsimp [w]
    field_simp

omit [CharP K 3] in
/-- On the same open chart the elliptic coordinates uniquely determine
the two quartic coordinates. -/
theorem quartic_chart_injective {t τ z v z' v' : K} (ht : t≠0) (hτ : τ^2=t)
    (hx : coverX t τ z v≠t) (heX : coverX t τ z v=coverX t τ z' v')
    (heY : coverY t τ z v=coverY t τ z' v') : z=z' ∧ v=v' := by
  have hτ₀ : τ≠0 := fun hz => ht (by rw [←hτ,hz,zero_pow (by decide : 2≠0)])
  have identity (Z V : K) : τ*coverY t τ Z V=t*((t-coverX t τ Z V)*Z-coverX t τ Z V) := by
    rw [←hτ]
    unfold coverX coverY
    ring
  have h := identity z v
  rw [heY,identity,←heX] at h
  have hz : z=z' := (mul_left_cancel₀ (sub_ne_zero.mpr hx.symm)
    (sub_left_inj.mp (mul_left_cancel₀ ht h))).symm
  subst z'
  exact ⟨rfl,mul_left_cancel₀ hτ₀ (sub_right_inj.mp heX)⟩

theorem cover_equation {a t τ z v : K} (ht : t≠0) (hτ : τ^2=t) (h : OnQuartic a t z v) :
    (coverY t τ z v)^2=(coverX t τ z v)^3-t^2*a*coverX t τ z v+t^3*a := by
  have hτ₀ : τ≠0 := by rintro rfl; simp_all
  have hq : (v/τ)^2=z^4+z^3+a := by
    rw [div_pow,hτ,div_eq_iff ht]
    exact (show v^2=t*(z^4+z^3+a) from h).trans (mul_comm ..)
  have he := quartic_to_cubic char_three_two_ne_zero hq
  rw [char_three_four,one_mul] at he
  rw [coverX_formula hτ hτ₀,coverY_formula hτ hτ₀,mul_pow,he,←hτ]
  ring

variable [DecidableEq K]

private def twistPoint {a t : K} (ha : a≠0) (ht : t≠0) (x y : K)
    (h : y^2=x^3-t^2*a*x+t^3*a) : (TwistCurve a t).Point := by
  have hΔ : (TwistCurve a t).Δ≠0 := by
    rw [TwistCurve,shortModel_discriminant]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ht) ha)
  apply Point.some x y
  apply (equation_iff_nonsingular_of_Δ_ne_zero hΔ).1
  rw [equation_iff]
  simpa [TwistCurve,shortModel,sub_eq_add_neg] using h

/-- The geometric point associated to a quartic point and a choice of τ. -/
def coverPoint {a t τ : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t) (z v : K)
    (h : OnQuartic a t z v) : (TwistCurve a t).Point :=
  twistPoint ha ht _ _ (cover_equation ht hτ h)

/-- The center of the involution of the degree-two cover. -/
def coverCenter {a t τ : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t) : (TwistCurve a t).Point :=
  twistPoint ha ht t (t*τ) (by rw [←hτ]; ring)

omit [DecidableEq K] in
/-- Reversing the square root changes the sign of the ordinate in the
elliptic model and reverses the ordinate in the double cover. -/
theorem coverPoint_neg_root {a t τ z v : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t)
    (h : OnQuartic a t z v) :
    coverPoint ha ht (τ := -τ) (by simpa using hτ) z v h =
      -coverPoint ha ht hτ z (-v) (by simpa [OnQuartic] using h) := by
  change Point.some (coverX t (-τ) z v) (coverY t (-τ) z v) _ =
    -Point.some (coverX t τ z (-v)) (coverY t τ z (-v)) _
  rw [Point.neg_some]
  have hx : coverX t (-τ) z v=coverX t τ z (-v) := by simp [coverX]
  have hy : coverY t (-τ) z v=(TwistCurve a t).negY (coverX t τ z (-v)) (coverY t τ z (-v)) := by
    simp [coverY,TwistCurve,shortModel,negY,add_comm]
  simp [hx,hy]

private theorem cover_chord {a t τ z v : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t)
    (h : OnQuartic a t z v) :
    ¬(coverX t τ z v=coverX t τ z (-v) ∧ coverY t τ z v=(TwistCurve a t).negY (coverX t τ z (-v)) (coverY t τ z (-v))) ∧
      (TwistCurve a t).slope (coverX t τ z v) (coverX t τ z (-v)) (coverY t τ z v) (coverY t τ z (-v))= -τ*(z+1) := by
  have hτ₀ : τ≠0 := by rintro rfl; simp_all
  by_cases hv : v=0
  · subst v
    have hb : z^4+z^3+a=0 :=
      (mul_eq_zero.mp (by simpa only [OnQuartic,zero_pow (by decide : 2≠0)] using h.symm)).resolve_left ht
    have hz : z≠0 := by rintro rfl; simp [ha] at hb
    have hv₀ : t*τ*z^3≠0 := mul_ne_zero (mul_ne_zero ht hτ₀) (pow_ne_zero _ hz)
    have hy : coverY t τ z 0 ≠ (TwistCurve a t).negY (coverX t τ z 0) (coverY t τ z 0) := by
      intro he
      have he' : t*τ*z^3= -(t*τ*z^3) := by simpa [coverY,TwistCurve,shortModel,negY] using he
      exact (mul_ne_zero char_three_two_ne_zero hv₀) (by linear_combination he')
    simp only [neg_zero]
    refine ⟨fun he => hy he.2,?_⟩
    rw [slope_of_Y_ne rfl hy]
    change (3*(coverX t τ z 0)^2+2*0*coverX t τ z 0+ -(t^2*a)-0*coverY t τ z 0)/
      (coverY t τ z 0-(-coverY t τ z 0-0*coverX t τ z 0-0))= -τ*(z+1)
    simp only [char_three,zero_mul,mul_zero,zero_add,sub_zero,coverY,add_zero,sub_neg_eq_add,←two_mul,
      char_three_two,neg_one_mul]
    apply (div_eq_iff (neg_ne_zero.mpr hv₀)).2
    rw [←hτ]
    linear_combination -τ^4*hb
  · have hx : coverX t τ z v≠coverX t τ z (-v) := by
      intro he
      unfold coverX at he
      exact (mul_ne_zero (mul_ne_zero char_three_two_ne_zero hτ₀) hv) (by linear_combination -he)
    refine ⟨fun he => hx he.1,?_⟩
    rw [slope_of_X_ne hx]
    apply (div_eq_iff (sub_ne_zero.mpr hx)).2
    unfold coverX coverY
    rw [←hτ]
    ring

/-- On the elliptic group the quartic involution interchanges P and
the complementary point (t,tτ)−P. This includes the tangent at a branch point. -/
theorem coverPoint_add_involution {a t τ z v : K} (ha : a≠0) (ht : t≠0)
    (hτ : τ^2=t) (h : OnQuartic a t z v) :
    coverPoint ha ht hτ z v h + coverPoint ha ht hτ z (-v) (by simpa [OnQuartic] using h) =
      coverCenter ha ht hτ := by
  obtain ⟨hne,hm⟩ := cover_chord ha ht hτ h
  let W := TwistCurve a t
  let m := -τ*(z+1)
  let x := coverX t τ z v
  let x' := coverX t τ z (-v)
  let y := coverY t τ z v
  let y' := coverY t τ z (-v)
  have hx : W.addX x x' m=t := by
    change m^2+0*m-0-x-x'=t
    dsimp [x,x',m,coverX]
    rw [←hτ]
    linear_combination τ^2*z^2*(char_three (K:=K))
  have hy : W.addY x x' y m=t*τ := by
    rw [addY,negAddY,hx]
    change -(m*(t-x)+y)-0*t-0=t*τ
    dsimp [x,y,m,coverX,coverY]
    rw [←hτ]
    ring
  change Point.some x y _ + Point.some x' y' _ = Point.some t (t*τ) _
  rw [Point.add_some hne]
  change Point.some (W.addX x x' (W.slope x x' y y')) (W.addY x x' y (W.slope x x' y y')) _ =
    Point.some t (t*τ) _
  have hm' : W.slope x x' y y'=m := hm
  simp only [hm',hx,hy]

/-- Changing the chosen square root translates every point on the
quartic by the same elliptic point. -/
theorem coverPoint_change_root {a t τ z v : K} (ha : a≠0) (ht : t≠0)
    (hτ : τ^2=t) (h : OnQuartic a t z v) :
    coverPoint ha ht (τ := -τ) (by simpa using hτ) z v h =
      coverPoint ha ht hτ z v h-coverCenter ha ht hτ := by
  rw [coverPoint_neg_root ha ht hτ h,←coverPoint_add_involution ha ht hτ h]
  abel

/-- The branch locus, in the reciprocal coordinate. -/
abbrev BranchRoots (a : K) := {z : K // (reciprocalPolynomial a).IsRoot z}

omit [CharP K 3] [DecidableEq K] in
theorem branch_onQuartic (a t : K) (r : BranchRoots a) : OnQuartic a t r.val 0 := by
  have hr : r.val^4+r.val^3+a=0 := by simpa [reciprocalPolynomial,IsRoot.def] using r.property
  simp [OnQuartic,hr]

/-- A branch root as an elliptic point over a chosen square root of t. -/
def branchPoint {a t τ : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t) (r : BranchRoots a) :
    (TwistCurve a t).Point := coverPoint ha ht hτ _ 0 (branch_onQuartic a t r)

theorem branchPoint_double {a t τ : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t) (r : BranchRoots a) :
    2 • branchPoint ha ht hτ r=coverCenter ha ht hτ := by
  simpa only [branchPoint,two_nsmul,neg_zero] using coverPoint_add_involution ha ht hτ (branch_onQuartic a t r)

omit [DecidableEq K] in
theorem branchPoint_injective {a t τ : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t) :
    Function.Injective (branchPoint ha ht hτ) := by
  intro r s he
  have hτ₀ : τ≠0 := fun hz => ht (by rw [←hτ,hz,zero_pow (by decide : 2≠0)])
  have hY : t*τ*r.val^3=t*τ*s.val^3 := by
    simpa only [coverY,mul_zero,add_zero] using (Point.some.inj he).2
  exact Subtype.ext ((frobenius K 3).injective (mul_left_cancel₀ (mul_ne_zero ht hτ₀) hY))

end
end Fpt.CharThree
