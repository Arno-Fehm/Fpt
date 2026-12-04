import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Rational-valued tests on morphisms remain separating after dyadic extension. -/
namespace Fpt.MilneConstant.TateGraph
open scoped TensorProduct
noncomputable section
variable {k K M : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup M]
  [Module K M] [Module k M] [IsScalarTower k K M] {ι : Type*}

/-- No finite-rank hypothesis on the rational morphisms or on the test family
is needed. Expand the coefficients, rather than the morphisms, in a basis. -/
theorem separating_tests_on_scalar_span (U : Submodule k M)
    (test : ι → M →ₗ[K] K) (ground : ι → U →ₗ[k] k)
    (rational : ∀ i (u : U), test i u.val = algebraMap k K (ground i u))
    (separate : ∀ u : U, (∀ i, ground i u = 0) → u = 0)
    {x : M} (hx : x ∈ Submodule.span K (U : Set M)) (zero : ∀ i, test i x = 0) : x = 0 := by
  classical
  have hr : x ∈ LinearMap.range (U.subtype.liftBaseChange K) := by
    simpa [LinearMap.range_liftBaseChange] using hx
  obtain ⟨t,rfl⟩ := hr
  let b := Module.Basis.ofVectorSpace k K
  let coords := TensorProduct.equivFinsuppOfBasisLeft (N := U) b
  have pair (i : ι) (j : Module.Basis.ofVectorSpaceIndex k K) (z : K ⊗[k] U) :
      ground i (coords z j) = b.repr (test i (U.subtype.liftBaseChange K z)) j := by
    induction z using TensorProduct.inductionOn with
    | tmul c u =>
      simp only [coords, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        map_smul, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, rational,
        smul_eq_mul]
      rw [mul_comm c, ← Algebra.smul_def, map_smul]
      simp [smul_eq_mul, mul_comm]
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
  have ht : coords t = 0 := by
    apply Finsupp.ext
    intro j
    apply separate
    intro i
    rw [pair, zero, map_zero]
    rfl
  have eq : t = 0 := coords.injective (ht.trans (map_zero coords).symm)
  rw [eq,map_zero]

end
end Fpt.MilneConstant.TateGraph
