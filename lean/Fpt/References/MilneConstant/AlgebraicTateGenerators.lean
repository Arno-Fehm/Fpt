import Fpt.References.MilneConstant.BoundedGraphModels
import WeilConjectures.AlgebraicGeometry.AbelianVariety.GeometricPoints
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Finite generation of the integral lattice spanned by the algebraic
endomorphisms acting on the geometric Tate module. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj AddCommGroup
universe u
noncomputable section
local notation "R" => ℤ_[2]
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]

/-- The arbitrary geometric separable-closure model used for the torsion
graphs has the usual Tate rank `2 dim A`. -/
theorem geometric_tate_basis : Nonempty (T (Gp (K:=K) A) ≃ₗ[R] (Fin (2*IsAbelianVariety.dim A) → R)) :=
  tateModule.nonempty_linearEquiv_of_natCard_eq 2 _ (divides_geometric_two A) _
    (IsAbelianVariety.natCard_torsionBy_points A (K':=K) 3 2 (by decide) (by decide))

section Generators
variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {I : Type*} [Fintype I]

/-- Any set of integral Tate actions has finite generators for its
`ℤ₂`-span. They can be chosen among the original abelian-group endomorphisms. -/
theorem finite_tate_generators (b : T (X×Y) ≃ₗ[R] (I → R)) (H : Set (AddMonoid.End (X×Y))) :
    ∃ (D : Type u) (_ : Fintype D) (gs : D → AddMonoid.End (X×Y)), (∀ i, gs i∈H) ∧
      ∀ g∈H, ∃ a : D→R, tateModule.map (ℓ:=2) g=combination gs a := by
  classical
  let acts := tateModule.map (ℓ:=2) '' H
  have : Module.Free R (T (X×Y)) := Module.Free.of_equiv b.symm
  have : Module.Finite R (T (X×Y)) := Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  have fg : (Submodule.span R acts).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset («R» := R) acts).mp fg
  choose g hg hact using fun i : s => hs i.property
  refine ⟨s,inferInstance,g,hg,fun h hh => ?_⟩
  have hr : Set.range (fun i : s => tateModule.map (ℓ:=2) (g i))=(s : Set _) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      change tateModule.map (ℓ:=2) (g i)∈s
      rw [hact i];exact i.property
    · intro hz; exact ⟨⟨z,hz⟩,hact _⟩
  have mem : tateModule.map (ℓ:=2) h ∈ Submodule.span R acts := Submodule.subset_span ⟨h,hh,rfl⟩
  rw [eq,←hr] at mem
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp mem
  exact ⟨a,ha.symm⟩
end Generators

variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable (u : T (Gp (K:=K) J) →ₗ[R] T (Gp (K:=K) E))

/-- A uniform degree bound for projective models, by itself, now yields a
linear combination of ground-field endomorphisms whose rational image is
the graph. All freeness, finite-generation and compactness ingredients
are supplied for the actual abelian varieties. -/
theorem algebraic_graph_of_finite_models {I : Type*} [Finite I]
    (M : ∀ n, GraphModel u n) (label : ℕ → I)
    (finite_models : ∀ {m n}, label m=label n → Nonempty ((M m).carrier ≅ (M n).carrier)) :
    ∃ (D : Type u) (_ : Fintype D) (gs : D → AddMonoid.End (Gp (K:=K) J × Gp (K:=K) E)),
      (∀ i, gs i∈algebraicProductEndomorphisms) ∧ ∃ (m : ℕ) (a : D→R),
      (∀ t, graphDifference u (combination gs a t)=0) ∧
      ∀ t, graphDifference u t=0 → (2:ℤ)^m • t∈LinearMap.range (combination gs a) := by
  classical
  have : IsAbelianVariety (J⊗E) := product_abelian J E
  obtain ⟨b₀⟩ := geometric_tate_basis (K:=K) (J⊗E)
  let b := (tateModule.congr (ℓ:=2) (productGeometricPoints (K:=K) (A:=J) (B:=E))).trans b₀
  obtain ⟨c⟩ := geometric_tate_basis (K:=K) E
  obtain ⟨D,d,gs,hgs,span⟩ := finite_tate_generators b algebraicProductEndomorphisms
  refine ⟨D,d,gs,hgs,limiting_graph label b c gs u (fun {m n} h => ?_)⟩
  obtain ⟨e⟩ := finite_models h
  obtain ⟨w,hw⟩ := group_iso_from_scheme_iso e
  obtain ⟨t,ht⟩ := models_isomorphic u (M m) (M n) w
  exact ⟨t,span _ ht⟩

end
end Fpt.MilneConstant.TateGraph
