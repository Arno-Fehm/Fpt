import Fpt.References.MilneConstant.AlgebraicTateActions
import Fpt.References.MilneConstant.RationalTateAlgebra

/-! The mixed finite-field Tate comparison from its two geometric inputs:
finitely many graph quotient models and semisimplicity of the rational
algebra of endomorphisms acting on the product. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj AddCommGroup
open scoped TensorProduct
universe u
noncomputable section
local notation "R" => ℤ_[2]
local notation "F" => ℚ_[2]
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
local notation "S" => geometricTateAlgebra (K:=K) (J:=J) (E:=E)
variable (u : T (Gp (K:=K) J) →ₗ[R] T (Gp (K:=K) E))

/-- Every power of two in the conclusion arises from one rational inner
inverse. The quotient isogenies, finite geometric torsion and integral
Tate lattices used by the argument are those of the given varieties. -/
theorem mixed_tate_of_finite_models [IsSemisimpleRing (F ⊗[R] S)] {I : Type*} [Finite I]
    (M : ∀ n, GraphModel u n) (label : ℕ → I)
    (finite_models : ∀ {m n}, label m=label n → Nonempty ((M m).carrier ≅ (M n).carrier)) :
    ∃ r : ℕ, (2:R)^r • u ∈ geometricMixedSpan (K:=K) (J:=J) (E:=E) := by
  obtain ⟨D,d,gs,hgs,m,c,hup,hdown⟩ := algebraic_graph_of_finite_models u M label finite_models
  let g := combination gs c
  have hg : g∈S := by
    change (∑ i, c i • tateModule.map (ℓ:=2) (gs i))∈(S).toSubmodule
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Algebra.subset_adjoin ⟨gs i,hgs i,rfl⟩))
  have : Module.IsTorsionFree R S := Module.IsTorsionFree.of_smul_eq_zero (fun (r : R) (b : S) h => by
    by_cases hr : r=0
    · exact Or.inl hr
    · right
      apply Subtype.ext; apply LinearMap.ext
      intro t
      exact (smul_eq_zero.mp (congrArg (fun w : (S) => w.val t) h)).resolve_left hr)
  let a : S := ⟨tateFirstProjector*g,(S).mul_mem tateFirstProjector_algebraic hg⟩
  obtain ⟨r,b,hb⟩ := scaled_inner_inverse S a
  have hi : (tateFirstProjector*g)*b.val*(tateFirstProjector*g)=(2:R)^r • (tateFirstProjector*g) :=
    congrArg Subtype.val hb
  refine ⟨r,?_⟩
  rw [recover_scaled_tate_graph u g b.val r m hi hup hdown]
  exact mixed_entry_mem ((S).mul_mem hg b.property)

/-- A degree bound in one fixed projective space is enough to instantiate
the isomorphism finiteness hypothesis over a finite field. -/
theorem mixed_tate_of_bounded_models [Finite k] [IsSemisimpleRing (F ⊗[R] S)]
    (M : ∀ n, GraphModel u n) (σ : Type u) [Finite σ] (d : ℕ)
    (bounded : ∀ n, HasBoundedEquations σ d (M n).carrier) :
    ∃ r : ℕ, (2:R)^r • u ∈ geometricMixedSpan (K:=K) (J:=J) (E:=E) := by
  obtain ⟨label,h⟩ := finite_abelian_models_of_bounded_equations (fun n => (M n).carrier) σ d bounded
  have : Finite (MvPolynomial.restrictTotalDegree σ k d) := Module.finite_of_finite k
  apply mixed_tate_of_finite_models u M label
  intro m n e
  obtain ⟨i,_⟩ := h e
  exact ⟨i⟩

end
end Fpt.MilneConstant.TateGraph
