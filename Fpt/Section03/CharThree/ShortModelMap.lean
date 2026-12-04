import Fpt.Section03.CharThree.TwoTorsion

/-! The coordinate change x↦u²x+r, y↦u³y on short Weierstrass models
is an isomorphism of the actual elliptic point groups. This covers both
quadratic twist scaling and the finite extension to the constant model. -/
namespace Fpt.CharThree
noncomputable section
open WeierstrassCurve.Affine
variable {K : Type} [Field K] [CharP K 3]

private abbrev S (a b : K) := (shortModel a b).toAffine

omit [CharP K 3] in
private theorem shortEquation (a b x y : K) :
    (S a b).Equation x y ↔ y^2=x^3-a*x+b := by simp [equation_iff,shortModel,sub_eq_add_neg]

private theorem scaledEquation {a b A B u r : K} (hu : u≠0) (hA : A=u^4*a)
    (hB : B=u^6*b-r^3+A*r) (x y : K) :
    (S A B).Equation (u^2*x+r) (u^3*y) ↔ (S a b).Equation x y := by
  rw [shortEquation,shortEquation]
  have he : (u^3*y)^2-((u^2*x+r)^3-A*(u^2*x+r)+B)=u^6*(y^2-(x^3-a*x+b)) := by
    rw [hB,hA]
    linear_combination -(u^4*x^2*r+u^2*x*r^2)*(CharP.cast_eq_zero K 3)
  calc
    _ ↔ (u^3*y)^2-((u^2*x+r)^3-A*(u^2*x+r)+B)=0 := sub_eq_zero.symm
    _ ↔ y^2-(x^3-a*x+b)=0 := by rw [he,mul_eq_zero,or_iff_right (pow_ne_zero _ hu)]
    _ ↔ _ := sub_eq_zero

private def scaledPoint {a b A B u r : K} (hu : u≠0) (hA : A=u^4*a) (hB : B=u^6*b-r^3+A*r)
    (ha : a≠0) : (S a b).Point → (S A B).Point
  | .zero => .zero
  | .some x y h => .some (u^2*x+r) (u^3*y) (by
      let : (S A B).IsElliptic := shortModel_elliptic (by rw [hA]; exact mul_ne_zero (pow_ne_zero _ hu) ha)
      exact ((S A B).equation_iff_nonsingular).mp ((scaledEquation hu hA hB x y).mpr h.1))

private theorem scaledPoint_bijective {a b A B u r : K} (hu : u≠0) (hA : A=u^4*a)
    (hB : B=u^6*b-r^3+A*r) (ha : a≠0) : Function.Bijective (scaledPoint hu hA hB ha) := by
  constructor
  · rintro (_ | ⟨x,y,h⟩) (_ | ⟨X,Y,H⟩) he
    · rfl
    · cases he
    · cases he
    · obtain ⟨hx,hy⟩ := Point.some.inj he
      have h₁ : x=X := mul_left_cancel₀ (pow_ne_zero _ hu) (add_right_cancel hx)
      have h₂ : y=Y := mul_left_cancel₀ (pow_ne_zero _ hu) hy
      subst X; subst Y; rfl
  · rintro (_ | ⟨X,Y,H⟩)
    · exact ⟨0,rfl⟩
    · let x := (X-r)/u^2
      let y := Y/u^3
      have hx : u^2*x+r=X := by dsimp [x]; field_simp; ring
      have hy : u^3*y=Y := by dsimp [y]; field_simp
      let : (S a b).IsElliptic := shortModel_elliptic ha
      have he : (S a b).Nonsingular x y := by
        apply (S a b).equation_iff_nonsingular.mp
        apply (scaledEquation hu hA hB x y).mp
        simpa only [hx,hy] using H.1
      exact ⟨.some x y he,by change Point.some (u^2*x+r) (u^3*y) _=Point.some X Y H; simp only [hx,hy]⟩

variable [DecidableEq K]

omit [CharP K 3] in
private theorem slopeRatio {u : K} (hu : u≠0) (n : ℕ) (c d : K) :
    (u^(n+1)*c)/(u^n*d)=u*(c/d) := by
  by_cases hd : d=0
  · simp [hd]
  · field_simp
    ring

private theorem scaledSlope {a b A B u r : K} (hu : u≠0) (hA : A=u^4*a) (x X y Y : K) :
    (S A B).slope (u^2*x+r) (u^2*X+r) (u^3*y) (u^3*Y)=u*(S a b).slope x X y Y := by
  have hx : u^2*x+r=u^2*X+r ↔ x=X := by simp [hu]
  have hy : u^3*y=(S A B).negY (u^2*X+r) (u^3*Y) ↔ y=(S a b).negY X Y := by
    simp only [S,shortModel,negY,zero_mul,sub_zero,←mul_neg,mul_right_inj' (pow_ne_zero _ hu)]
  by_cases hx₀ : x=X
  · by_cases hy₀ : y=(S a b).negY X Y
    · rw [slope_of_Y_eq (hx.mpr hx₀) (hy.mpr hy₀),slope_of_Y_eq hx₀ hy₀,mul_zero]
    · rw [slope_of_Y_ne (hx.mpr hx₀) (hy.not.mpr hy₀),slope_of_Y_ne hx₀ hy₀]
      have h3 : (3:K)=0 := CharP.cast_eq_zero K 3
      simp only [S,shortModel,WeierstrassCurve.toAffine,negY,h3,zero_mul,mul_zero,add_zero,zero_add,
        sub_zero,sub_neg_eq_add,hA]
      simpa only [mul_neg,mul_add] using slopeRatio hu 3 (-a) (y+y)
  · rw [slope_of_X_ne (hx.not.mpr hx₀),slope_of_X_ne hx₀]
    rw [add_sub_add_right_eq_sub,←mul_sub,←mul_sub]
    exact slopeRatio hu 2 (y-Y) (x-X)

omit [DecidableEq K] in
private theorem scaledAddX (a b A B u r x X m : K) :
    (S A B).addX (u^2*x+r) (u^2*X+r) (u*m)=u^2*(S a b).addX x X m+r := by
  simp only [S,shortModel,WeierstrassCurve.toAffine,addX,zero_mul,add_zero,sub_zero]
  linear_combination -r*(CharP.cast_eq_zero K 3)

omit [DecidableEq K] in
private theorem scaledAddY (a b A B u r x X y m : K) :
    (S A B).addY (u^2*x+r) (u^2*X+r) (u^3*y) (u*m)=u^3*(S a b).addY x X y m := by
  rw [addY,negAddY,scaledAddX,addY,negAddY]
  simp only [S,shortModel,WeierstrassCurve.toAffine,negY,zero_mul,sub_zero]
  ring

private theorem scaledPoint_add {a b A B u r : K} (hu : u≠0) (hA : A=u^4*a) (hB : B=u^6*b-r^3+A*r)
    (ha : a≠0) (P Q : (S a b).Point) :
    scaledPoint hu hA hB ha (P+Q)=scaledPoint hu hA hB ha P+scaledPoint hu hA hB ha Q := by
  rcases P with (_ | ⟨x,y,h⟩)
  · change scaledPoint hu hA hB ha (0+Q)=0+scaledPoint hu hA hB ha Q
    rw [zero_add,zero_add]
  rcases Q with (_ | ⟨X,Y,H⟩)
  · change scaledPoint hu hA hB ha (Point.some x y h+0)=scaledPoint hu hA hB ha (Point.some x y h)+0
    rw [add_zero,add_zero]
  have hxy : (u^2*x+r=u^2*X+r ∧ u^3*y=(S A B).negY (u^2*X+r) (u^3*Y)) ↔
      (x=X ∧ y=(S a b).negY X Y) := by
    have hx : u^2*x+r=u^2*X+r ↔ x=X := by simp [hu]
    have hy : u^3*y= -(u^3*Y) ↔ y= -Y := by rw [←mul_neg,mul_right_inj' (pow_ne_zero _ hu)]
    simpa only [S,shortModel,negY,zero_mul,sub_zero] using and_congr hx hy
  by_cases hc : x=X ∧ y=(S a b).negY X Y
  · rw [Point.add_of_Y_eq hc.1 hc.2]
    change 0=Point.some _ _ _+Point.some _ _ _
    exact (Point.add_of_Y_eq ((hxy.mpr hc).1) ((hxy.mpr hc).2)).symm
  · rw [Point.add_some hc]
    change Point.some _ _ _=Point.some _ _ _+Point.some _ _ _
    rw [Point.add_some (hxy.not.mpr hc)]
    let m := (S a b).slope x X y Y
    let m' := (S A B).slope (u^2*x+r) (u^2*X+r) (u^3*y) (u^3*Y)
    change Point.some (u^2*(S a b).addX x X m+r) (u^3*(S a b).addY x X y m) _=
      Point.some ((S A B).addX (u^2*x+r) (u^2*X+r) m') ((S A B).addY (u^2*x+r) (u^2*X+r) (u^3*y) m') _
    have hm : m'=u*m := scaledSlope hu hA x X y Y
    simp only [hm,scaledAddX a b,scaledAddY a b]

/-- The isomorphism of the actual elliptic point groups induced by
the change of variables x↦u²x+r, y↦u³y. -/
def shortModelPointEquiv {a b A B u r : K} (hu : u≠0) (hA : A=u^4*a) (hB : B=u^6*b-r^3+A*r)
    (ha : a≠0) : (shortModel a b).toAffine.Point ≃+ (shortModel A B).toAffine.Point := by
  let f : (S a b).Point →+ (S A B).Point :=
    { toFun := scaledPoint hu hA hB ha, map_zero' := rfl, map_add' := scaledPoint_add hu hA hB ha }
  exact AddEquiv.ofBijective f (scaledPoint_bijective hu hA hB ha)

theorem shortModelPointEquiv_some {a b A B u r x y : K} (hu : u≠0) (hA : A=u^4*a)
    (hB : B=u^6*b-r^3+A*r) (ha : a≠0) (h : (shortModel a b).toAffine.Nonsingular x y) :
    ∃ h' : (shortModel A B).toAffine.Nonsingular (u^2*x+r) (u^3*y),
      shortModelPointEquiv hu hA hB ha (Point.some x y h)=Point.some _ _ h' := ⟨_,rfl⟩

/-- The coordinate trivialization induces an additive equivalence from
the actual points of the constant curve Y²=X³−X. -/
def constantPointEquiv {a b e d : K} (ha : a≠0) (he : e^3-a*e+b=0) (hd : d^4=a) :
    (constantModel K).toAffine.Point ≃+ (shortModel a b).toAffine.Point :=
  shortModelPointEquiv (u:=d) (r:=e) (fun hz => ha (by rw [←hd,hz]; simp))
    (by rw [hd,mul_one]) (by linear_combination he) one_ne_zero

omit [DecidableEq K] in
/-- Over one finite Galois extension, the actual group of rational points
of a smooth short model is the point group of the constant elliptic curve. -/
theorem finite_galois_constant_points (a b : K) (ha : a≠0) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      letI : DecidableEq L := Classical.decEq _
      Nonempty ((constantModel L).toAffine.Point ≃+ (shortModel (algebraMap K L a) (algebraMap K L b)).toAffine.Point) := by
  classical
  obtain ⟨L,e,d,he,hd⟩ := finite_galois_trivializing_coordinates a b ha
  refine ⟨L,?_⟩
  let : DecidableEq L := Classical.decEq _
  exact ⟨constantPointEquiv ((_root_.map_ne_zero (algebraMap K L)).2 ha) he hd⟩

end
end Fpt.CharThree
