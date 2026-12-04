import Fpt.References.MilneTate.LocalHilbertDescent
import Fpt.References.MilneTate.LocalHilbertNorm

/-! Identification of the zero locus of the continuous quadratic Brauer
cup with the binary norm form, including the split case. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler
noncomputable section

variable {K : Type*} [Field K] [NeZero (2:SeparableClosure K)]

private theorem divide_conjugate {F : Type*} [Field F] (b v : F) (hb : b ≠ 0) (hv : v ≠ 0) :
    b/(b/v) = v := by rw [div_div_eq_mul_div]; field_simp

private theorem recover_norm {F : Type*} [Field F] (b v s : F) (hv : v ≠ 0) (hs : s ≠ 0) (h2 : (2:F) ≠ 0) :
    b = ((v+b/v)/2)^2 - s^2*((v-b/v)/(2*s))^2 := by
  field_simp
  ring

theorem squareClassCup_zero_iff_norm (a b : Kˣ) :
    squareClassCup K (QuotientGroup.mk a) (QuotientGroup.mk b) = 0 ↔
      ∃ x y : K, (b:K) = x^2-(a:K)*y^2 := by
  constructor
  swap
  · rintro ⟨x,y,h⟩
    exact squareClassCup_zero_of_norm a b x y h
  intro hz
  let S := SeparableClosure K
  let j := algebraMap K S
  let χ := quadraticCharacterMap (S:=S) a
  let B := Units.map j.toMonoidHom b
  obtain ⟨d,ho,hd⟩ := cyclic_factor_of_cup_zero a b hz
  obtain ⟨r, hr⟩ := radical_norm_witness χ B d ho hd
  obtain ⟨s,hs⟩ := IsSepClosed.exists_pow_nat_eq (j (a:K)) 2
  have sn : s ≠ 0 := fun h => a.ne_zero (j.injective (by simpa [h] using hs.symm))
  let v : S := (r:S)
  let w : S := j (b:K) / v
  have vn : v ≠ 0 := r.ne_zero
  have bn : j (b:K) ≠ 0 := (map_ne_zero j).mpr b.ne_zero
  have swapw : j (b:K) / w = v := divide_conjugate _ _ bn vn
  let X := (v + w)/2
  let Y := (v - w)/(2*s)
  have fixedXY (g : Gal(S/K)) : g X = X ∧ g Y = Y := by
    have g2 : g (2:S) = 2 := map_ofNat g 2
    have gv := congrArg Units.val (hr g)
    have gs := quadraticCharacterMap_on_root a s hs g
    change g s = (signUnit S (χ g):S)*s at gs
    by_cases h : χ g = 1
    · rw [if_pos h] at gv
      change g v = v at gv
      rw [h,map_one,Units.val_one,one_mul] at gs
      have gw : g w = w := by dsimp only [w,j]; rw [map_div₀,g.commutes,gv]
      simp [X,Y,map_div₀,gv,gw,gs,g2]
    · rw [if_neg h] at gv
      rw [Units.val_div_eq_div_val] at gv
      change g v = w at gv
      have neg : (signUnit S (χ g):S) = -1 := by simp [signUnit,h]
      rw [neg,neg_one_mul] at gs
      have gw : g w = v := by dsimp only [w,j]; rw [map_div₀,g.commutes,gv]; exact swapw
      simp only [X,Y,map_div₀,map_add,g2,gv,gw,map_sub,map_mul,gs]
      constructor
      · rw [add_comm]
      · simp [mul_neg,div_neg,← neg_div,neg_sub]
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun g => (fixedXY g).1)
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun g => (fixedXY g).2)
  refine ⟨x,y,j.injective ?_⟩
  change j x = X at hx
  change j y = Y at hy
  rw [map_sub,map_mul,map_pow,map_pow,hx,hy,← hs]
  exact recover_norm _ _ _ vn sn (NeZero.ne _)

end
end Fpt.MilneTate
