import Fpt.Section03.General.EllipticReduction
import Fpt.Section03.General.DVRComparison
import Fpt.Section03.CharThree.Isotrivial

/-! Halving points in the kernel of good reduction in characteristic three.
For a point (x,y) reducing to infinity, the tangent through (x,-y) has
small slope s. Its reciprocal coordinate satisfies a monic Hensel equation. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace Fpt.EllipticReduction WeierstrassCurve

private theorem small_tangent {K : Type} [Field K] [Valued K Γ] [CompleteSpace K]
    (hπ : ∃ π : K, Valued.v π = WithZero.exp (-1 : ℤ))
    {a y : K} (ha : Valued.v a ≤ 1) (hy : 1 < Valued.v y) :
    ∃ s : K, Valued.v s < 1 ∧ s^4 + y*s + a = 0 := by
  let v : Valuation K Γ := Valued.v
  let O := integers K
  have hy₀ : y≠0 := by rintro rfl; simp at hy
  have hε : v (a^3/y^4)<1 := by
    rw [map_div₀,map_pow,map_pow,div_lt_one₀ (pow_pos (zero_lt_one.trans hy) _)]
    exact (pow_le_one₀ zero_le ha).trans_lt (one_lt_pow₀ hy (by decide : 4≠0))
  let ε : O := ⟨a^3/y^4,hε.le⟩
  let f : O[X] := X^4 + (-X^3+C ε)
  have hm : f.Monic := by
    apply monic_X_pow_add
    compute_degree
    decide
  have hs : v ((f.eval 1 : O) : K)<1 := by simpa [f,ε] using hε
  have hd : v ((f.derivative.eval 1 : O) : K)=1 := by
    have e : f.derivative.eval 1=1 := by simp [f]; ring
    rw [e]
    exact v.map_one
  obtain ⟨z,hz,hnear⟩ := hensel K hπ f hm 1 hs hd
  have hzv : v (z:K)=1 := by
    have he : (z:K)=1+((z:K)-1) := by ring
    rw [he]
    exact (v.map_add_eq_of_lt_left (by simpa using hnear)).trans v.map_one
  have hz₀ : (z:K)≠0 := fun h => by simp [h] at hzv
  have he : (z:K)^4-(z:K)^3+a^3/y^4=0 := by
    have e : z^4-z^3+ε=0 := by simpa [f,IsRoot.def,sub_eq_add_neg,add_assoc] using hz
    exact congrArg Subtype.val e
  refine ⟨-a/(y*(z:K)),?_,?_⟩
  · rw [map_div₀,v.map_neg,map_mul,hzv,mul_one,div_lt_one₀ (zero_lt_one.trans hy)]
    exact ha.trans_lt hy
  · field_simp at he ⊢
    linear_combination a*he

private theorem tangent_half {K : Type} [Field K] [CharP K 3] [DecidableEq K]
    {a b x y s : K} (ha : a ≠ 0) (hxy : (shortModel a b).toAffine.Nonsingular x y)
    (hs : s^4+y*s+a=0) :
    ∃ h' : (shortModel a b).toAffine.Nonsingular (x-s^2) (-s^3-y),
      2 • Affine.Point.some _ _ h' = .some x y hxy := by
  let W := (shortModel a b).toAffine
  have : W.IsElliptic := shortModel_elliptic (b:=b) ha
  have h3 : (3:K)=0 := CharP.cast_eq_zero _ 3
  have h2 : (2:K)= -1 := by linear_combination h3
  have eqP : y^2=x^3-a*x+b := by
    have eqP := (W.equation_iff x y).mp hxy.1
    simpa [W,shortModel,sub_eq_add_neg] using eqP
  let u := x-s^2
  let v := -s^3-y
  have hv : s*v=a := by dsimp [v]; linear_combination -hs
  have hv₀ : v≠0 := by rintro h; simp [h,ha.symm] at hv
  have hE : W.Nonsingular u v := by
    apply W.equation_iff_nonsingular.mp
    rw [W.equation_iff]
    change v^2+0*u*v+0*v=u^3+0*u^2+(-a)*u+b
    dsimp [u,v]
    linear_combination eqP - s^2*hs + (s^6+s^3*y+x^2*s^2-x*s^4)*h3
  have hy : v ≠ W.negY u v := by
    intro e
    have e' : v= -v := by simpa [W,shortModel,Affine.negY] using e
    exact hv₀ (by linear_combination -e' + v*h3)
  have hslope : W.slope u u v v=s := by
    have hform : W.slope u u v v = -a/(2*v) := by
      rw [W.slope_of_Y_ne rfl hy]
      simp [W,shortModel,Affine.negY,h3,two_mul]
    rw [hform,h2,neg_one_mul,neg_div_neg_eq]
    exact (div_eq_iff hv₀).mpr hv.symm
  have hx : W.addX u u s=x := by
    dsimp [W,shortModel,Affine.addX,u]
    linear_combination (s^2-x)*h3
  have hy' : W.addY u u v s=y := by
    rw [Affine.addY,Affine.negAddY,hx]
    dsimp [W,shortModel,Affine.negY,u,v]
    ring
  refine ⟨hE,?_⟩
  rw [two_nsmul,Affine.Point.add_of_Y_ne hy,Affine.Point.some.injEq]
  change W.addX u u (W.slope u u v v)=x ∧ W.addY u u v (W.slope u u v v)=y
  rw [hslope]
  exact ⟨hx,hy'⟩

/-- Every point in the kernel of good reduction at any completion of k(T)
is twice a point in the same kernel, for the short models in §3.3. -/
theorem double_reduction_kernel {k : Type} [Field k] [CharP k 3] (P : Place k)
    [DecidableEq (FieldAt P)] [DecidableEq (IsLocalRing.ResidueField (integers (FieldAt P)))]
    (a b : FieldAt P) (ha : a≠0) (ha' : Valued.v a≤1)
    [(shortModel a b).HasGoodReduction (integers (FieldAt P))] :
    ∀ X ∈ (reductionHom (integers (FieldAt P)) (shortModel a b)).ker,
      ∃ Y ∈ (reductionHom (integers (FieldAt P)) (shortModel a b)).ker, 2 • Y=X := by
  let K := FieldAt P
  let O := integers K
  let W := shortModel a b
  let : CharP K 3 := ((inclusion P).charP_iff_charP 3).mp inferInstance
  rintro (_ | ⟨x,y,hxy⟩) hX
  · exact ⟨0,AddSubgroup.zero_mem _,by rw [nsmul_zero]; rfl⟩
  change WeierstrassCurve.reducePoint_alt O W (.some x y hxy)=.zero at hX
  have hxin := (WeierstrassCurve.reducePoint_some_eq_zero_iff O W hxy).mp hX
  obtain ⟨n,hn,_,hy⟩ := WeierstrassCurve.exists_valuation_eq_exp_of_not_le_one O W hxy.1 hxin
  rw [dvr_valuation_eq] at hy hxin
  have hyp : 1 < Valued.v y := by rw [hy,WithZero.one_lt_exp_iff]; omega
  obtain ⟨s,hsmall,hs⟩ := small_tangent (uniformizer P) ha' hyp
  obtain ⟨hQ,hdouble⟩ := tangent_half ha hxy hs
  refine ⟨.some _ _ hQ,?_,hdouble⟩
  apply (WeierstrassCurve.reducePoint_some_eq_zero_iff O W hQ).mpr
  rw [dvr_valuation_eq]
  let v : Valuation K Γ := Valued.v
  change ¬ v (x-s^2) ≤ 1
  have hlt : v (-(s^2)) < v x := by
    rw [v.map_neg,map_pow]
    exact (pow_le_one₀ zero_le hsmall.le).trans_lt (lt_of_not_ge hxin)
  rwa [sub_eq_add_neg,v.map_add_eq_of_lt_left hlt]

end
end Fpt.CharThree
