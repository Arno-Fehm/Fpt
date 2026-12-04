import Fpt.References.MilneConstant.QuotientRigidIsom
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.CoordinateModel
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Bounded projective equations over a finite field give finitely many
isomorphism classes of graph quotients. The bound is uniform in the
finite torsion level. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k]

/-- Existence of a projective embedding in fixed coordinates whose image
is cut out set-theoretically by equations of degree at most `D`. For
reduced varieties equality of these loci determines the embedded scheme. -/
def HasBoundedEquations (σ : Type u) (D : ℕ) (A : Over (Spec (.of k))) : Prop :=
  let grading := MvPolynomial.homogeneousSubmodule σ k
  letI : GradedAlgebra grading := MvPolynomial.gradedAlgebra
  ∃ (j : A.left ⟶ Proj grading), IsClosedImmersion j ∧ j ≫ Proj.toSpecBase grading=A.hom ∧
    ∃ s : Set (MvPolynomial.restrictTotalDegree σ k D),
      Set.range j=ProjectiveSpectrum.zeroLocus grading (Subtype.val '' s)

theorem finite_abelian_models_of_bounded_equations [Finite k] {I : Type*} (A : I → Over (Spec (.of k)))
    [∀ t, GrpObj (A t)] [∀ t, IsAbelianVariety (A t)] (σ : Type u) [Finite σ] (D : ℕ)
    (bounded : ∀ t, HasBoundedEquations σ D (A t)) :
    ∃ (label : I → Set (MvPolynomial.restrictTotalDegree σ k D)),
      ∀ {s t}, label s=label t → ∃ e : A s ≅ A t, IsMonHom e.hom := by
  classical
  choose j hj w l hl using bounded
  refine ⟨l,fun {s t} eq => ?_⟩
  have : IsReduced (A s).left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (A s).hom
  have : IsReduced (A t).left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (A t).hom
  obtain ⟨e,he⟩ := IsClosedImmersion.exists_iso_of_range_eq (j s) (j t) (by rw [hl s,hl t,eq])
  let z : A s ≅ A t := Over.isoMk e (by rw [←w t,←Category.assoc,he,w s])
  exact group_iso_from_scheme_iso z

variable {K : Type u} [Field K] [CharP k 3] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable (u : T (Gp (K:=K) J) →ₗ[ℤ_[2]] T (Gp (K:=K) E))

/-- For every pair of isomorphic finite-level graph quotients the forward
and reverse isogenies give an algebraic endomorphism. Bounded equations
over the finite ground field suffice for the finite-index compactness step. -/
theorem bounded_models_approximate [Finite k] (M : ∀ n, GraphModel u n)
    (σ : Type u) [Finite σ] (D : ℕ) (bounded : ∀ n, HasBoundedEquations σ D (M n).carrier) :
    ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ g ∈ algebraicProductEndomorphisms (K:=K) (J:=J) (E:=E),
      LinearMap.range (AddCommGroup.tateModule.map (ℓ:=2) g) ≤
        LinearMap.range (AddCommGroup.tateModule.map (reverse u n)) ∧
      ∀ t, t ∈ LinearMap.range (AddCommGroup.tateModule.map (ℓ:=2) (reverse u n)) →
        (2:ℤ)^m • t ∈ LinearMap.range (AddCommGroup.tateModule.map g) := by
  obtain ⟨label,h⟩ := finite_abelian_models_of_bounded_equations (fun n => (M n).carrier) σ D bounded
  have : Finite (MvPolynomial.restrictTotalDegree σ k D) := Module.finite_of_finite k
  apply uniform_graph_approximations u label
  intro m n e
  obtain ⟨i,hi⟩ := h e
  exact models_isomorphic u (M m) (M n) i

end
end Fpt.MilneConstant.TateGraph
