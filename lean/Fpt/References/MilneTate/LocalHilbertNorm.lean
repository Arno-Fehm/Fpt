import Fpt.References.MilneTate.LocalHilbertCup

/-! A quadratic norm gives a coboundary for the actual Brauer cup.
If `s² = a`, `t² = b` and `b = x² − a y²`, the auxiliary unit is
`t / (x + y s)`. This argument also covers split quadratic algebras. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Fpt.PoonenStoll
noncomputable section

variable {K : Type*} [Field K]
local notation "Ks" => SeparableClosure K
variable [NeZero (2:SeparableClosure K)]

theorem squareClassCup_zero_of_norm (a b : Kˣ) (x y : K)
    (hnorm : (b:K) = x^2 - (a:K)*y^2) :
    squareClassCup K (QuotientGroup.mk a) (QuotientGroup.mk b) = 0 := by
  let j := algebraMap K Ks
  obtain ⟨s,hs⟩ := IsSepClosed.exists_pow_nat_eq (j (a:K)) 2
  obtain ⟨t,ht⟩ := IsSepClosed.exists_pow_nat_eq (j (b:K)) 2
  let d := j x + j y*s
  let d' := j x - j y*s
  have pair : d*d' = t^2 := by
    change (j x + j y*s)*(j x - j y*s) = t^2
    rw [ht,hnorm,map_sub,map_mul,map_pow,map_pow,← hs]
    ring
  have tn : t ≠ 0 := fun h => b.ne_zero (j.injective (by simpa [h] using ht.symm))
  have dp : d*d' ≠ 0 := pair ▸ pow_ne_zero 2 tn
  have dn : d ≠ 0 := left_ne_zero_of_mul dp
  have dn' : d' ≠ 0 := right_ne_zero_of_mul dp
  let r := Units.mk0 (t / d) (div_ne_zero tn dn)
  let R : Brauer.Scalars K := Additive.ofMul r
  let χ := quadraticCharacterMap (S:=Ks) a
  let ψ := quadraticCharacterMap (S:=Ks) b
  rw [squareClassCup_mk]
  apply quadraticCharacterCup_zero_of_twisted_eigenvector K χ ψ R
  intro g
  have gs := quadraticCharacterMap_on_root a s hs g
  have gt := quadraticCharacterMap_on_root b t ht g
  change g s = (signUnit Ks (χ g) : Ks)*s at gs
  change g t = (signUnit Ks (ψ g) : Ks)*t at gt
  by_cases e : χ g = 1
  · rw [if_pos e]
    apply Units.ext
    change g (t/d) = (signUnit Ks (ψ g) : Ks) * (t/d)
    have gd : g d = d := by
      dsimp only [d,j]
      rw [map_add,map_mul,g.commutes,g.commutes,gs,e,map_one,Units.val_one,one_mul]
    rw [map_div₀,gt,gd]
    ring
  · rw [if_neg e]
    apply Units.ext
    change g (t/d) = (signUnit Ks (ψ g) : Ks) * (t/d)⁻¹
    have sn : (signUnit Ks (χ g) : Ks) = -1 := by simp [signUnit,e]
    have gd : g d = d' := by
      dsimp only [d,d',j]
      rw [map_add,map_mul,g.commutes,g.commutes,gs,sn]
      ring
    rw [map_div₀,gt,gd]
    have ratio : t/d' = (t/d)⁻¹ := by
      rw [inv_div]
      field_simp
      linear_combination -pair
    calc
      _ = (signUnit Ks (ψ g) : Ks) * (t/d') := by ring
      _ = _ := congrArg _ ratio

/-- The Steinberg relation in Fpt's continuous cohomological Brauer group. -/
theorem squareClassCup_one_sub (a : Kˣ) (ha : (a:K) ≠ 1) :
    squareClassCup K (QuotientGroup.mk a)
      (QuotientGroup.mk (Units.mk0 (1-(a:K)) (sub_ne_zero.mpr ha.symm))) = 0 :=
  squareClassCup_zero_of_norm a _ 1 1 (by simp)

end
end Fpt.MilneTate
