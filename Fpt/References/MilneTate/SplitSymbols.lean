import Fpt.References.MilneTate.LocalHilbertBilinear
import Fpt.References.MilneTate.LocalHilbertNorm

/-! The three scalar cups for two points on a split cubic sum to zero.
At a root the missing coordinate is the product of its differences
from the other two roots. -/
namespace Fpt.MilneTate.SplitSymbols
open Fpt.MilneLocalEuler Fpt.PoonenStoll
noncomputable section
attribute [local instance] Classical.decEq
variable {K : Type*} [Field K]

def coordinate (r s t x : K) : K := if x=r then (r-s)*(r-t) else x-r

def coordinateUnit {r s t : K} (hrs : r ≠ s) (hrt : r ≠ t) (x : K) : Kˣ :=
  Units.mk0 (coordinate r s t x) (by
    by_cases h : x=r
    · simpa [coordinate,h] using mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)
    · simpa [coordinate,h] using sub_ne_zero.mpr h)

theorem coordinate_product_square {r s t x y : K} (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    (hy : y^2 = (x-r)*(x-s)*(x-t)) :
    ∃ z : K, coordinate r s t x * coordinate s t r x * coordinate t r s x = z^2 := by
  by_cases hr : x=r
  · refine ⟨(r-s)*(r-t),?_⟩
    simp [coordinate,hr,hrs,hrt]; ring
  by_cases hs : x=s
  · refine ⟨(s-r)*(s-t),?_⟩
    simp [coordinate,hs,hrs.symm,hst]; ring
  by_cases ht : x=t
  · refine ⟨(t-r)*(t-s),?_⟩
    simp [coordinate,ht,hrt.symm,hst.symm]; ring
  exact ⟨y,by simpa [coordinate,hr,hs,ht] using hy.symm⟩

variable [NeZero (2:SeparableClosure K)]

abbrev symbol (a b : Kˣ) : Brauer.Group K :=
  squareClassCup K (QuotientGroup.mk a) (QuotientGroup.mk b)

private abbrev cl (a : Kˣ) : Additive (squareClasses K) := Additive.ofMul (QuotientGroup.mk a)

private theorem mul_left (a b d : Kˣ) : symbol (a*b) d = symbol a d + symbol b d :=
  DFunLike.congr_fun (map_add (squareClassCupPairing K) (cl a) (cl b)) (cl d)

private theorem mul_right (a b d : Kˣ) : symbol a (b*d) = symbol a b + symbol a d :=
  map_add (squareClassCupPairing K (cl a)) (cl b) (cl d)

private theorem div_left (a b d : Kˣ) : symbol (a/b) d = symbol a d - symbol b d :=
  DFunLike.congr_fun (map_sub (squareClassCupPairing K) (cl a) (cl b)) (cl d)

private theorem div_right (a b d : Kˣ) : symbol a (b/d) = symbol a b - symbol a d :=
  map_sub (squareClassCupPairing K (cl a)) (cl b) (cl d)

private theorem double_zero (a b : Kˣ) : symbol a b + symbol a b = 0 := by
  rw [← mul_right]
  exact squareClassCup_zero_of_norm a (b*b) (b:K) 0 (by simp [pow_two])

private theorem skew_diagonal (a : Kˣ) : symbol a (-1) + symbol a a = 0 := by
  rw [← mul_right]
  exact squareClassCup_zero_of_norm a ((-1)*a) 0 1 (by simp)

theorem symmetric (a b : Kˣ) : symbol a b = symbol b a := by
  have h := skew_diagonal (a*b)
  simp only [mul_left,mul_right] at h
  have ha := skew_diagonal a
  have hb := skew_diagonal b
  have hc := double_zero (K:=K) b a
  linear_combination (norm := abel) h - ha - hb - hc

theorem difference (a b d : Kˣ) (hd : (d:K) = (a:K)-(b:K)) :
    symbol a b = symbol a (-1) + symbol a d + symbol b d := by
  have norm : symbol (a/d) (((-1)*b)/d) = 0 := by
    apply squareClassCup_zero_of_norm _ _ 1 1
    simp only [Units.val_div_eq_div_val,Units.val_mul,Units.val_neg,Units.val_one]
    field_simp [d.ne_zero]
    rw [hd]; ring
  simp only [div_left,div_right,mul_right] at norm
  rw [symmetric d b] at norm
  have d0 := skew_diagonal d
  have dn := double_zero d (-1)
  have an := double_zero a (-1)
  linear_combination (norm := abel) norm - d0 + dn - an

private theorem coordinate_difference {r s t x x' : K} (hrs : r≠s) (hrt : r≠t)
    (hxx' : x ≠ x') (d : Kˣ) (hd : (d:K) = x-x') :
    let a := coordinateUnit hrs hrt x
    let b := coordinateUnit hrs hrt x'
    symbol a b = symbol a (-1) + symbol a d + symbol b d := by
  intro a b
  by_cases h : x=r
  · have hb : b = (-1)*d := Units.ext (by
      change coordinate r s t x' = (-1:K)*d
      rw [coordinate,if_neg (fun e => hxx' (h.trans e.symm)),hd,h]; ring)
    rw [hb,mul_right,mul_left,symmetric (-1:Kˣ) d,skew_diagonal,add_zero]
  by_cases h' : x'=r
  · have ha : a = d := Units.ext (by change coordinate r s t x = (d:K); rw [coordinate,if_neg h,hd,h'])
    rw [ha,symmetric d b,skew_diagonal,zero_add]
  exact difference a b d (by change (d:K) = coordinate r s t x - coordinate r s t x'
                             rw [coordinate,if_neg h,coordinate,if_neg h',hd]; ring)

theorem sum_coordinate_cups {r s t x x' y y' : K} (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    (hxx' : x ≠ x') (hy : y^2=(x-r)*(x-s)*(x-t)) (hy' : y'^2=(x'-r)*(x'-s)*(x'-t)) :
    symbol (coordinateUnit hrs hrt x) (coordinateUnit hrs hrt x') +
      symbol (coordinateUnit hst hrs.symm x) (coordinateUnit hst hrs.symm x') +
      symbol (coordinateUnit hrt.symm hst.symm x) (coordinateUnit hrt.symm hst.symm x') = 0 := by
  let d := Units.mk0 (x-x') (sub_ne_zero.mpr hxx')
  have cancel (u v : K) (eqn : v^2=(u-r)*(u-s)*(u-t)) (a : Kˣ) :
      symbol (coordinateUnit hrs hrt u) a + symbol (coordinateUnit hst hrs.symm u) a +
      symbol (coordinateUnit hrt.symm hst.symm u) a = 0 := by
    rw [← mul_left,← mul_left,symmetric]
    obtain ⟨z,hz⟩ := coordinate_product_square hrs hrt hst eqn
    apply squareClassCup_zero_of_norm _ _ z 0
    simpa [coordinateUnit] using hz
  rw [coordinate_difference hrs hrt hxx' d rfl,coordinate_difference hst hrs.symm hxx' d rfl,
    coordinate_difference hrt.symm hst.symm hxx' d rfl]
  have h1 := cancel x y hy (-1)
  have h2 := cancel x y hy d
  have h3 := cancel x' y' hy' d
  linear_combination (norm := abel) h1 + h2 + h3

end
end Fpt.MilneTate.SplitSymbols
