import Fpt.References.MilneConstant.ArithmeticLagrangianPower
import Fpt.References.MilneConstant.ArithmeticTateProjections
import Fpt.References.MilneConstant.IsotropicThetaImage

/-! Images of invariant graphs under algebraic Tate operators and ground projections. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry MonoidalCategory
open Scheme.Modules
open scoped TensorProduct
noncomputable section
set_option quotPrecheck false
universe u
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K]
    [Finite k] [IsAlgClosed K] [IsSepClosure k K]
local notation "Q" => ℚ_[2]
local notation "R" => ℤ_[2]
local notation "V(" X ")" => (Q ⊗[R] T (Gp (k := k) (K := K) X))

/-- A subspace obtained by projecting the image of an algebraic Tate operator
on an auxiliary abelian variety over the same ground field. -/
def HasProjectedTateImage (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (W : Submodule Q V(A)) : Prop :=
  ∃ (Z : Over (Spec (.of k))) (_ : GrpObj Z) (_ : IsAbelianVariety Z)
      (D : Submodule Q V(Z)) (p : V(Z) →ₗ[Q] V(A)),
    p ∈ rationalTateSpan (K := K) Z A ∧ D.map p = W ∧
      ∃ g ∈ algebraicTateSpan (K := K) Z, LinearMap.range (g.baseChange Q) = D

set_option maxHeartbeats 1500000 in
private theorem projectedImage_of_recovery {Γ : Type u}
    (Z A : Over (Spec (.of k))) [GrpObj Z] [IsAbelianVariety Z] [GrpObj A] [IsAbelianVariety A]
    (e : V(Z) ≃ₗ[Q] (Fin 4 → V(A)) × (Fin 4 → V(A)))
    (C : LinearMap.BilinForm Q V(Z)) (act : Γ → V(Z) →ₗ[Q] V(Z))
    (W : Submodule Q V(A))
    (maps : ∀ (p : V(Z) →ₗ[Q] V(A)) (c : Fin 4 → Q),
      (∀ x, p x = (e x).1 0 + ∑ i, c i • (e x).2 i) → p ∈ rationalTateSpan (K := K) Z A)
    (images : ∀ (D : Submodule Q V(Z)), (∀ x ∈ D, ∀ y ∈ D, C x y = 0) →
      C.orthogonal D = D → (∀ σ x, x ∈ D → act σ x ∈ D) →
      ∃ g ∈ algebraicTateSpan (K := K) Z, LinearMap.range (g.baseChange Q) = D)
    (recovery : ∃ D p, LagrangianRecovery e C act W D p) :
    HasProjectedTateImage (K := K) A W := by
  obtain ⟨D, p, data⟩ := recovery
  obtain ⟨c, hc⟩ := data.projection
  exact ⟨Z, inferInstance, inferInstance, D, p, maps p c hc, data.map_eq,
    images D data.isotropic data.orthogonal data.stable⟩

private local instance productAbelianForImage (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] : IsAbelianVariety (A ⊗ B) := product_abelian A B

variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
private local instance imageFourthAbelian : IsAbelianVariety (groundFourth A) :=
  product_abelian (A ⊗ A) (A ⊗ A)
private local instance imageEighthAbelian : IsAbelianVariety (groundEighth A) :=
  product_abelian (groundFourth A) (groundFourth A)

local notation "A₄" => ((A ⊗ A) ⊗ (A ⊗ A))
local notation "A₈" => (A₄ ⊗ A₄)
variable (L : A.left.Modules) [L.IsInvertible] (symm : Nonempty (overPullback ι[A] L ≅ L))

local notation "L₄" => productPolarization (A ⊗ A) (productPolarization A L)
local notation "L₈" => productPolarization A₄ L₄
local notation "h₄" => productPolarization_symmetric (A ⊗ A) (productPolarization A L)
  (productPolarization_symmetric A L symm)
local notation "h₈" => productPolarization_symmetric A₄ L₄ h₄

set_option maxHeartbeats 1500000 in
private theorem eighth_image_of_theta (lin : LinearizesIsotropicTheta k K)
    (ample : IsAmple A.hom L) (D : Submodule Q V(A₈))
    (iso : ∀ x ∈ D, ∀ y ∈ D, eighthGroundThetaScalar (K := K) A L symm x y = 0)
    (ortho : (eighthGroundThetaScalar (K := K) A L symm).orthogonal D = D)
    (stable : ∀ σ x, x ∈ D → rationalGeometricPointAction (K := K) A₈ σ x ∈ D) :
    ∃ g ∈ algebraicTateSpan (K := K) A₈, LinearMap.range (g.baseChange Q) = D := by
  have amp : IsAmple (A₈).hom L₈ := eighthPolarization_ample A L ample
  have : (L₈).IsInvertible := amp.isInvertible
  unfold eighthGroundThetaScalar at iso ortho
  with_reducible exact algebraic_image_of_arithmetic_theta k K lin A₈ L₈ h₈ amp D iso ortho stable

set_option maxHeartbeats 1300000 in
private theorem projectedTateImage_of_lagrangian (lin : LinearizesIsotropicTheta k K)
    (ample : IsAmple A.hom L) (W : Submodule Q V(A))
    (lagrangian : ∃ (D : Submodule Q V(A₈)) (p : V(A₈) →ₗ[Q] V(A)),
      ArithmeticLagrangianData (K := K) A L symm W D p) :
    HasProjectedTateImage (K := K) A W := by
  with_reducible
    exact projectedImage_of_recovery (K := K) A₈ A (rationalEighthTateEquiv (K := K) A)
      (eighthGroundThetaScalar (K := K) A L symm) (rationalGeometricPointAction (K := K) A₈) W
      (recoveryProjection_mem_rationalTateSpan (k := k) (K := K) A)
      (eighth_image_of_theta (K := K) A L symm lin ample) lagrangian

set_option maxHeartbeats 1000000 in
/-- The graph of an equivariant map of rational Tate modules is the projection
of an algebraic Tate image if isotropic level kernels admit theta linearizations. -/
theorem projectedTateImage_of_equivariant_graph (lin : LinearizesIsotropicTheta k K)
    (X Y : Over (Spec (.of k))) [GrpObj X] [GrpObj Y] [IsAbelianVariety X] [IsAbelianVariety Y]
    (u : V(X) →ₗ[Q] V(Y))
    (equivariant : ∀ (σ : K ≃ₐ[k] K) x,
      u (rationalGeometricPointAction X σ x) = rationalGeometricPointAction Y σ (u x)) :
    HasProjectedTateImage (K := K) (X ⊗ Y)
      (u.graph.comap (rationalProductTateEquiv (K := K)).toLinearMap) := by
  obtain ⟨M, hM, amp, h⟩ :=
    IsAbelianVariety.exists_isInvertible_isAmple_nonempty_iso_overPullback_inv (X ⊗ Y)
  exact projectedTateImage_of_lagrangian (K := K) (X ⊗ Y) M h lin amp _
    (exists_arithmeticLagrangian_recovering_graph (K := K) (J := X) (E := Y) M h amp u equivariant)

end
end Fpt.MilneConstant.TateGraph
