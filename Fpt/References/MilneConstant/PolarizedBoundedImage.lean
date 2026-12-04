import Fpt.References.MilneConstant.PolarizedIsogenyImage
import Fpt.References.MilneConstant.BoundedGraphModels
import Fpt.References.MilneConstant.TatePolarizedSubgroupQuotient

/-! Projective equations for the finite quotient varieties in Tate's image argument. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AddCommGroup AlgebraicGeometry
open TatePolarizedLattice
open scoped TensorProduct
noncomputable section
universe u
variable {k K : Type u} [Field k] [CharP k 3] [Finite k] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "V" => Q ⊗[R] T (Gp (K := K) A)

/-- Uniform ground-field equations for the level quotients suffice to realize
the given invariant subspace as the rational image of an algebraic Tate operator. -/
theorem algebraic_image_of_bounded_quotients (W : Submodule Q V)
    (stable : ∀ (s : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A s)).baseChange Q x ∈ W)
    (σ : Type u) [Finite σ] (d : ℕ)
    (bounded : ∀ n (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B]
      (q : A ⟶ B) [IsIsogeny q], PresentsLevelImage A q W n → HasBoundedEquations σ d B) :
    ∃ f ∈ algebraicTateSpan (K := K) A, LinearMap.range (f.baseChange Q) = W := by
  classical
  choose B grp av q v iq iv qv vq kernel lattice presented using
    exists_levelImage_quotient_presented A W stable
  letI : ∀ n, GrpObj (B n) := grp
  letI : ∀ n, IsAbelianVariety (B n) := av
  letI : ∀ n, IsIsogeny (q n) := iq
  letI : ∀ n, IsIsogeny (v n) := iv
  obtain ⟨label, iso⟩ := finite_abelian_models_of_bounded_equations B σ d
    (fun n => bounded n (B n) (q n) (presented n))
  have : Finite (MvPolynomial.restrictTotalDegree σ k d) := Module.finite_of_finite k
  apply algebraic_image_of_finite_polarized_models A W B q v vq lattice label
  intro m n h
  exact ⟨(iso h).choose⟩

end
end Fpt.MilneConstant.TateGraph
