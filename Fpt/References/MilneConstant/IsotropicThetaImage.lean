import Fpt.References.MilneConstant.ProjectiveDegreeEquations
import Fpt.References.MilneConstant.ArithmeticTatePower
import Fpt.References.MilneConstant.ThetaBaseChangeNondegeneracy

/-! Applying the finite-model theorem to the arithmetic theta form. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry
open Scheme.Modules
open scoped TensorProduct
noncomputable section
set_option quotPrecheck false
universe u
variable (k K : Type u) [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K]
    [IsAlgClosed K] [IsSepClosure k K]
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "V(" X ")" => (Q ⊗[R] T (Gp (K := K) X))

/-- Arithmetic input for the symmetrized bundle on a single level kernel.
No choice of reverse isogeny or model label occurs in this condition. -/
def LinearizesIsotropicTheta : Prop :=
  ∀ (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) [L.IsInvertible] (symm : Nonempty (overPullback ι[A] L ≅ L))
    (D : Submodule Q V(A)),
    (∀ x ∈ D, ∀ y ∈ D, groundThetaScalar (K := K) A L symm x y = 0) →
    ∀ (n : ℕ) (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B]
      (q : A ⟶ B) [IsIsogeny q], PresentsLevelImage A q D n →
      HasGroundKernelLinearization q (L.symmetrisation.tensorPow (2^n))

theorem algebraic_image_of_arithmetic_theta [Finite k]
    (lin : LinearizesIsotropicTheta k K)
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) [L.IsInvertible] (symm : Nonempty (overPullback ι[A] L ≅ L))
    (ample : IsAmple A.hom L) (D : Submodule Q V(A))
    (isotropic : ∀ x ∈ D, ∀ y ∈ D, groundThetaScalar (K := K) A L symm x y = 0)
    (orthogonal : (groundThetaScalar (K := K) A L symm).orthogonal D = D)
    (stable : ∀ σ x, x ∈ D → rationalGeometricPointAction (K := K) A σ x ∈ D) :
    ∃ f ∈ algebraicTateSpan (K := K) A, LinearMap.range (f.baseChange Q) = D := by
  have perfect : (groundThetaScalar (K := K) A L symm).Nondegenerate :=
    geometricThetaScalarForm_nondegenerate (K := K) A _
      (nonempty_iso_inv_geometricBaseChange (K := K) A L symm) (ample.pullback_of_field K)
  have maximal (W : Submodule Q V(A)) (incl : D ≤ W)
      (iso : ∀ x ∈ W, ∀ y ∈ W, groundThetaScalar (K := K) A L symm x y = 0) : W ≤ D := by
    intro x hx
    rw [← orthogonal]
    exact fun y hy => iso y (incl hy) x hx
  apply algebraic_image_of_kernelLinearizations A D stable (groundThetaScalar (K := K) A L symm)
    (groundThetaScalar_alt (K := K) A L symm) perfect isotropic maximal L.symmetrisation
    (IsAbelianVariety.isAmple_symmetrisation A L ample)
  intro n B _ _ q v _ _ _ _ presented
  exact lin A L symm D isotropic n B q presented

end
end Fpt.MilneConstant.TateGraph
