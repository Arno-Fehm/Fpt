import Fpt.References.MilneConstant.TateGraphRecovery
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.TorsionFree

/-! Clearing powers of two in a rationalized, possibly noncommutative
endomorphism algebra. -/
namespace Fpt.MilneConstant.TateGraph
open scoped TensorProduct nonZeroDivisors
noncomputable section
local notation "R" => ℤ_[2]
local notation "F" => ℚ_[2]
variable (S : Type*) [Ring S] [Algebra R S]

theorem clear_rational_tensor (y : F ⊗[R] S) :
    ∃ (n : ℕ) (b : S), Algebra.TensorProduct.includeRight (A:=F) b=(2:R)^n • y := by
  let j : S →ₐ[R] F ⊗[R] S := Algebra.TensorProduct.includeRight
  obtain ⟨⟨a,t⟩,ht⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R F S 1) y
  have h : (t:R) • y=j a := ht
  have ne : (t:R)≠0 := mem_nonZeroDivisors_iff_ne_zero.mp t.property
  let v := PadicInt.unitCoeff ne
  let n := (t:R).valuation
  have fact : (t:R)=(v:R)*(2:R)^n := PadicInt.unitCoeff_spec ne
  refine ⟨n,(↑v⁻¹:R) • a,?_⟩
  change j ((↑v⁻¹:R) • a)=_
  rw [map_smul,←h,fact,←mul_smul,←mul_assoc,Units.inv_mul,one_mul]

/-- In a semisimple rational endomorphism algebra take an inner inverse
and clear its denominator. Torsion freeness ensures the rational identity descends
to the original endomorphism lattice. -/
theorem scaled_inner_inverse [Module.IsTorsionFree R S] [IsSemisimpleRing (F ⊗[R] S)] (a : S) :
    ∃ (n : ℕ) (b : S), a*b*a=(2:R)^n • a := by
  let j : S →ₐ[R] F ⊗[R] S := Algebra.TensorProduct.includeRight
  obtain ⟨z,hz⟩ := inner_inverse (j a)
  obtain ⟨n,b,hb⟩ := clear_rational_tensor S z
  have inj : Function.Injective j :=
    (IsLocalizedModule.injective_iff_isRegular R⁰ (TensorProduct.mk R F S 1)).mpr
      fun z => (isRegular_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp z.property)).isSMulRegular
  refine ⟨n,b,inj ?_⟩
  change j b=(2:R)^n • z at hb
  rw [map_mul,map_mul,map_smul,hb,mul_smul_comm,smul_mul_assoc,hz]

end
end Fpt.MilneConstant.TateGraph
