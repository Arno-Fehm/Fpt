import Fpt.References.MilneConstant.PolarizedImageCompactness
import Fpt.References.MilneConstant.ScalarTatePairing

/-! Recovering the exact rational image after passing to a limit of quotient isogenies. -/
namespace Fpt.MilneConstant.TateGraph
open AddCommGroup TatePolarizedLattice
open scoped TensorProduct Pointwise
noncomputable section
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
variable {G : Type*} [AddCommGroup G]
local notation "T" => tateModule 2 G
local notation "V" => Q ⊗[R] T

/-- The two integral inclusions from the compactness argument give equality
with the prescribed subspace after denominators are inverted. -/
theorem range_baseChange_of_lattice_bounds (W : Submodule Q V) (f : Module.End R T) (r : ℕ)
    (upper : LinearMap.range f ≤ integralLattice W)
    (lower : (2 : R)^r • integralLattice W ≤ LinearMap.range f) :
    LinearMap.range (f.baseChange Q) = W := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    obtain ⟨m,s,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul z
    rw [LinearMap.baseChange_tmul]
    have hs : (1 : Q) ⊗ₜ[R] f s ∈ W := upper ⟨s,rfl⟩
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using W.smul_mem _ hs
  · intro z hz
    obtain ⟨m,s,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul z
    have two : (2 : Q)^m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hs : s ∈ integralLattice W := by
      change (1 : Q) ⊗ₜ[R] s ∈ W
      simpa [TensorProduct.smul_tmul', smul_eq_mul, two] using W.smul_mem ((2 : Q)^m) hz
    have mem : (2 : R)^r • s ∈ (2 : R)^r • integralLattice W :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨s,hs,rfl⟩
    obtain ⟨v,hv⟩ := lower mem
    refine ⟨(((2 : Q)^m)⁻¹ * ((2 : Q)^r)⁻¹) ⊗ₜ[R] v, ?_⟩
    rw [LinearMap.baseChange_tmul, hv, ← TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def, map_pow, map_ofNat]
    field_simp <;> norm_num
end
end Fpt.MilneConstant.TateGraph
