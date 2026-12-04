import Fpt.References.MilneGoodReduction.GoodReductionTorsion
import Fpt.References.MilneLocalEuler.SquareClassesLocal
import Fpt.References.MilneTate.KummerIndexGroup

/-! For the constant curve in characteristic three the kernel of reduction
over a Henselian discrete valuation ring is uniquely two-divisible. This
works after finite extension of the original completion. -/
namespace Fpt.MilneTate
noncomputable section
open Fpt.CharThree Fpt.EllipticReduction Fpt.MilneGoodReduction
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
attribute [local instance] Classical.decEq

variable {K : Type} {Γ : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero Γ]

/-- In the tangent formula for the constant curve, the slope at a half
of a point with nonintegral ordinate is a root of s⁴+ys+1. -/
private theorem small_constant_slope (v : Valuation K Γ)
    [HenselianRing v.integer (maximalIdeal v.integer)] {y : K} (hy : 1 < v y) :
    ∃ s : K, v s < 1 ∧ s^4 + y*s+1 = 0 := by
  let R := v.integer
  have hy₀ : y ≠ 0 := by rintro rfl; simp at hy
  have hε : v (1/y^4) < 1 := by
    rw [map_div₀,map_one,map_pow,one_div,inv_lt_one₀ (pow_pos (zero_lt_one.trans hy) _)]
    exact one_lt_pow₀ hy (by decide)
  let ε : R := ⟨1/y^4,hε.le⟩
  let f : R[X] := X^4 + (-X^3 + C ε)
  have hm : f.Monic := by apply monic_X_pow_add; compute_degree; decide
  have hres : f.eval 1 ∈ maximalIdeal R := by
    have he : f.eval 1 = ε := by simp [f]
    rw [he,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact fun h => hε.ne ((Valuation.integer.integers v).one_of_isUnit h)
  have hd : f.derivative.eval 1 = 1 := by simp [f]; ring
  obtain ⟨z,hz,hnear⟩ := HenselianRing.is_henselian f hm 1 hres (by rw [hd,map_one]; exact isUnit_one)
  have hu : IsUnit z := by
    apply isUnit_of_map_unit (residue R)
    rw [← residue_eq_zero_iff] at hnear
    have h := hnear
    simp only [map_sub,map_one,sub_eq_zero] at h
    rw [h]; exact isUnit_one
  have hzv : v (z:K) = 1 := (Valuation.integer.integers v).one_of_isUnit hu
  have hz₀ : (z:K) ≠ 0 := by rintro hz0; simp [hz0] at hzv
  have he : (z:K)^4-(z:K)^3+1/y^4=0 := by
    have h : z^4-z^3+ε=0 := by simpa [f,IsRoot.def,sub_eq_add_neg,add_assoc] using hz
    exact congrArg Subtype.val h
  refine ⟨-1/(y*(z:K)),?_,?_⟩
  · rw [map_div₀,v.map_neg,map_one,map_mul,hzv,mul_one,one_div,inv_lt_one₀ (zero_lt_one.trans hy)]
    exact hy
  · field_simp at he ⊢
    linear_combination he

private theorem constant_tangent_half [DecidableEq K] {x y s : K}
    (hxy : (constantModel K).toAffine.Nonsingular x y) (hs : s^4+y*s+1=0) :
    ∃ h' : (constantModel K).toAffine.Nonsingular (x-s^2) (-s^3-y),
      2 • Point.some _ _ h' = .some x y hxy := by
  let W := (constantModel K).toAffine
  let : W.IsElliptic := shortModel_elliptic (b:=(0:K)) one_ne_zero
  have h3 : (3:K)=0 := CharP.cast_eq_zero K 3
  have h2 : (2:K)= -1 := by linear_combination h3
  have eqP : y^2=x^3-x := by
    simpa [W,constantModel,shortModel,sub_eq_add_neg] using (W.equation_iff x y).mp hxy.1
  let u := x-s^2
  let w := -s^3-y
  have hw : s*w=1 := by dsimp [w]; linear_combination -hs
  have hw₀ : w≠0 := by rintro h; simp [h] at hw
  have hE : W.Nonsingular u w := by
    apply W.equation_iff_nonsingular.mp
    rw [W.equation_iff]
    change w^2+0*u*w+0*w=u^3+0*u^2+(-1)*u+0
    dsimp [u,w]
    linear_combination eqP - s^2*hs + (s^6+s^3*y+x^2*s^2-x*s^4)*h3
  have hy : w ≠ W.negY u w := by
    intro e
    have e' : w= -w := by simpa [W,constantModel,shortModel,Affine.negY] using e
    exact hw₀ (by linear_combination -e' + w*h3)
  have slope : W.slope u u w w=s := by
    have hform : W.slope u u w w = -1/(2*w) := by
      rw [W.slope_of_Y_ne rfl hy]
      simp [W,constantModel,shortModel,Affine.negY,h3,two_mul]
    rw [hform,h2,neg_one_mul,neg_div_neg_eq]
    exact (div_eq_iff hw₀).mpr hw.symm
  have hx : W.addX u u s=x := by
    dsimp [W,constantModel,shortModel,Affine.addX,u]
    linear_combination (s^2-x)*h3
  have hy' : W.addY u u w s=y := by
    rw [Affine.addY,Affine.negAddY,hx]
    dsimp [W,constantModel,shortModel,Affine.negY,u,w]
    ring
  refine ⟨hE,?_⟩
  rw [two_nsmul,Point.add_of_Y_ne hy,Point.some.injEq]
  change W.addX u u (W.slope u u w w)=x ∧ W.addY u u w (W.slope u u w w)=y
  rw [slope]
  exact ⟨hx,hy'⟩

/-- The kernel of reduction of the constant curve admits unique halves
over every Henselian discrete valuation ring of characteristic three. -/
theorem constant_kernel_doubling {L : Type} [Field L] [CharP L 3] (v : Valuation L Γ)
    [IsDiscreteValuationRing v.integer] [HenselianRing v.integer (maximalIdeal v.integer)]
    [(constantModel L).HasGoodReduction v.integer] :
    Function.Bijective (nsmulAddMonoidHom (α:=(reductionHom v.integer (constantModel L)).ker) 2) := by
  let W := constantModel L
  let U := (reductionHom v.integer W).ker
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    exact Subtype.ext (reduction_kernel_two v W x.val (congrArg (fun y : U => y.val) h) x.property)
  · rintro ⟨(_ | ⟨x,y,hxy⟩),hX⟩
    · exact ⟨0,by apply Subtype.ext; simp; rfl⟩
    · have hnx := (reducePoint_some_eq_zero_iff v.integer W hxy).mp hX
      have hx : 1 < v x := lt_of_not_ge (fun h => hnx ((Fpt.LocalRamification.normalized_le_one_iff v x).mpr h))
      obtain ⟨n,hn,_,hy'⟩ := exists_valuation_eq_exp_of_not_le_one v.integer W hxy.1 hnx
      have hy : 1 < v y := lt_of_not_ge (fun h => by
        have hle := (Fpt.LocalRamification.normalized_le_one_iff v y).mpr h
        rw [hy',WithZero.exp_le_one_iff] at hle
        omega)
      obtain ⟨s,hsmall,hs⟩ := small_constant_slope v hy
      obtain ⟨hQ,hdouble⟩ := constant_tangent_half hxy hs
      refine ⟨⟨.some _ _ hQ,?_⟩,Subtype.ext hdouble⟩
      apply (reducePoint_some_eq_zero_iff v.integer W hQ).mpr
      rw [Fpt.LocalRamification.normalized_le_one_iff]
      have hlt : v (-(s^2)) < v x := by
        rw [v.map_neg,map_pow]
        exact (pow_le_one₀ zero_le hsmall.le).trans_lt hx
      rw [sub_eq_add_neg,v.map_add_eq_of_lt_left hlt]
      exact hx.not_ge

/-- The reduction image is finite over a finite residue field. -/
theorem constant_finiteTwoIndex {L : Type} [Field L] [CharP L 3] (v : Valuation L Γ)
    [IsDiscreteValuationRing v.integer] [HenselianRing v.integer (maximalIdeal v.integer)]
    [Finite (ResidueField v.integer)] : HasFiniteTwoIndex (constantModel L).toAffine.Point := by
  let W := constantModel L
  let : W.HasGoodReduction v.integer := short_goodReduction v (v.map_one) (by simp)
  let f := reductionHom v.integer W
  let : Finite (W.reduction v.integer).toAffine.Point := finite_points_over_finite_field _
  exact ⟨f.ker,Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange f).injective,
    constant_kernel_doubling v⟩

end
end Fpt.MilneTate
