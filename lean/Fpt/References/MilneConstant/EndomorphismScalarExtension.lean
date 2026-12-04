import Fpt.References.MilneConstant.EndomorphismTraceCriterion
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! Semisimplicity after extending the rational endomorphism algebra to the dyadic field. -/
namespace Fpt.MilneConstant.TateGraph
open scoped TensorProduct
noncomputable section
variable {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K]
  (A : Type*) [Ring A] [Algebra k A] [Module.Finite k A]

omit [Module.Finite k A] in
private theorem baseChange_left_multiplication (x : A) :
    (Algebra.lmul k A x).baseChange K =
      Algebra.lmul K (K ⊗[k] A) (1 ⊗ₜ[k] x) := by
  ext c
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- In regular-representation bases the two Gram matrices differ only
by the coefficient embedding. This handles noncommutative endomorphisms. -/
theorem semisimple_scalar_extension [CharZero k] [IsSemisimpleRing A] :
    IsSemisimpleRing (K ⊗[k] A) := by
  let b := Module.finBasis k A
  let B := actionTraceForm (Algebra.lmul k A)
  let C := actionTraceForm (Algebra.lmul K (K ⊗[k] A))
  have nd : B.Nondegenerate := actionTraceForm_nondegenerate _ Algebra.lmul_injective
  have gram : C.toMatrix (b.baseChange K) = (B.toMatrix b).map (algebraMap k K) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply,
      Module.Basis.baseChange_apply, B, C, actionTraceForm_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [← baseChange_left_multiplication, LinearMap.trace_baseChange]
  apply semisimple_of_actionTraceForm (Algebra.lmul K (K ⊗[k] A))
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange K)).mpr
  rw [show (actionTraceForm (Algebra.lmul K (K ⊗[k] A))).toMatrix (b.baseChange K) =
    (B.toMatrix b).map (algebraMap k K) from gram]
  exact ((algebraMap k K).map_det (B.toMatrix b)).symm.trans_ne
    ((map_ne_zero (algebraMap k K)).mpr
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp nd))

/-- The image algebra acting on a Tate space inherits semisimplicity.
Injectivity of the realization map is unnecessary for graph recovery. -/
theorem semisimple_realization_range [CharZero k] [IsSemisimpleRing A]
    {S : Type*} [Ring S] (ρ : (K ⊗[k] A) →+* S) : IsSemisimpleRing ρ.range := by
  let := semisimple_scalar_extension (k := k) K A
  exact ρ.rangeRestrict.isSemisimpleRing_of_surjective ρ.rangeRestrict_surjective

end
end Fpt.MilneConstant.TateGraph
