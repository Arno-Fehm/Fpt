import Fpt.References.MilneConstant.ShaArithmeticScalar
import Fpt.References.MilneConstant.ShaLocalMapMonodromy

/-! Arithmetic conjugation of the scalar Kummer function and its elliptic coordinate. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable {k D : Type} [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "H" => IntermediateField.fixingSubgroup (geometricConstantExtension k D (SeparableClosure D))

/-- Arithmetic conjugation preserves the geometric subgroup, directly on
the actual separable constants inside the fixed separable closure. -/
theorem conjugate_mem_geometric (σ : Galois D) (h : H) : σ*h.1*σ⁻¹ ∈ H := by
  have fixed := (IntermediateField.mem_fixingSubgroup_iff _ _).mp h.2
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem t ht =>
    change σ (h.1 (σ.symm t)) = t
    exact (congrArg (fun x => σ x) (fixed (σ.symm t)
      (IntermediateField.subset_adjoin _ _ (map_separable_constant σ.symm.toRingHom ht)))).trans (σ.apply_symm_apply t)
  | algebraMap a => exact (σ*h.1*σ⁻¹).commutes a
  | add _ _ _ _ ei ej => rw [map_add, ei, ej]
  | inv _ _ ei => rw [map_inv₀, ei]
  | mul _ _ _ _ ei ej => rw [map_mul, ei, ej]

variable (n : ℕ) (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)

/-- On elliptic torsion the conjugated geometric value is obtained by the
arithmetic Galois action on the original geometric point. -/
theorem torsionValue_conjugate (σ : Galois D) (h : H) :
    (torsionValue n z tz (σ * h.1 * σ⁻¹)).val = σ • (torsionValue n z tz h.1).val := by
  let g : H := ⟨_, conjugate_mem_geometric σ h⟩
  have : CharP S 3 := charP_of_injective_algebraMap (algebraMap k S).injective 3
  have fixed := geometricSubgroup_fixes_torsion k (E:=D) g n _ (torsionValue n z tz σ).2
  have eq := congrArg z.1 (show g.1 * σ = σ * h.1 by
    change (σ*h.1*σ⁻¹)*σ=σ*h.1
    rw [mul_assoc, inv_mul_cancel, mul_one])
  change g.1 • z.1 σ = z.1 σ at fixed
  rw [z.2.2 g.1 σ, z.2.2 σ h.1, fixed] at eq
  exact add_right_cancel (eq.trans (add_comm _ _))

/-- Conjugating a Kummer root sends the primitive root to its cyclotomic
conjugate and precomposes the elliptic scalar coordinate by the inverse Galois action. -/
theorem scalar_Kummer_conjugation (m : ℕ)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (x ζ : S) (act : ∀ h : H, h.1 x = ζ ^ (φ (torsionValue n z tz h.1)).val * x)
    (σ : Galois D) (h : H) :
    h.1 (σ x) = (σ ζ) ^ (φ (JacobianTate.action
      (DistribMulAction.toAddMonoidEnd (Galois D) (GeometricPoints (constantModel D)) σ⁻¹) n
      (torsionValue n z tz h.1))).val * σ x := by
  let h' : H := ⟨σ⁻¹*h.1*σ, by simpa using conjugate_mem_geometric σ⁻¹ h⟩
  have he : torsionValue n z tz h'.1 = JacobianTate.action
      (DistribMulAction.toAddMonoidEnd (Galois D) (GeometricPoints (constantModel D)) σ⁻¹) n
      (torsionValue n z tz h.1) := by
    apply Subtype.ext
    change z.1 (σ⁻¹*h.1*σ) = σ⁻¹ • z.1 h.1
    simpa only [inv_inv, torsionValue] using torsionValue_conjugate n z tz σ⁻¹ h
  have move : h.1 (σ x) = σ (h'.1 x) := (σ.apply_symm_apply (h.1 (σ x))).symm
  rw [move, act h', map_mul, map_pow, he]

end
end Fpt.MilneConstant.ShaTate
