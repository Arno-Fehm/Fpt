import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Fixed vectors in the scalar extension of an arbitrary vector space. -/

namespace Fpt.MilneConstant

open scoped TensorProduct

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  [AddCommGroup V] [Module k V]

/-- Invariant tensors over a Galois extension have a unique ground-field
coefficient vector. This applies to infinite Galois extensions and imposes
no finite-dimensionality condition on the vector space. -/
theorem existsUnique_of_galoisInvariantTensor (x : K ⊗[k] V)
    (h : ∀ σ : K ≃ₐ[k] K,
      TensorProduct.map σ.toAlgHom.toLinearMap (LinearMap.id : V →ₗ[k] V) x = x) :
    ∃! v : V, (1 : K) ⊗ₜ[k] v = x := by
  classical
  let b := Module.Free.chooseBasis k V
  let B := b.baseChange K
  have coeff (σ : K ≃ₐ[k] K) (z : K ⊗[k] V) (i : Module.Free.ChooseBasisIndex k V) :
      B.repr (TensorProduct.map σ.toAlgHom.toLinearMap (LinearMap.id : V →ₗ[k] V) z) i =
        σ (B.repr z i) := by
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
        simp [B, Algebra.smul_def]
    | add z₁ z₂ h₁ h₂ =>
        simp only [map_add, Finsupp.add_apply]
        exact congrArg₂ (· + ·) h₁ h₂
  have hc : ∀ i, ∃ a : k, algebraMap k K a = B.repr x i := by
    intro i
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [← coeff σ x i, h σ]
  choose c hc using hc
  let c₀ : Module.Free.ChooseBasisIndex k V →₀ k :=
    Finsupp.onFinset (B.repr x).support c fun i hi => by
      apply Finsupp.mem_support_iff.mpr
      rw [← hc i]
      exact (map_ne_zero (algebraMap k K)).mpr hi
  let v := b.repr.symm c₀
  have hv : (1 : K) ⊗ₜ[k] v = x := by
    apply B.repr.injective
    ext i
    simp [B, v, c₀, Algebra.smul_def, hc]
  refine ⟨v, hv, fun w hw => ?_⟩
  apply b.repr.injective
  ext i
  apply (algebraMap k K).injective
  simpa [B, Algebra.smul_def] using
    congrArg (fun z => B.repr z i) (hw.trans hv.symm)

end Fpt.MilneConstant
