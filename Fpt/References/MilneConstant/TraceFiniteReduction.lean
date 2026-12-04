import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Comparison of traces through a surjective semilinear reduction to a finite ring. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
variable {R S V U : Type*} [CommRing R] [CommRing S] [Finite S]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module S U]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : R →+* S}

/-- In equal finite free rank, reduction of any basis is a basis. -/
theorem finite_reduction_basis (b : Module.Basis ι R V) (b₀ : Module.Basis ι S U)
    (e : V →ₛₗ[φ] U) (onto : Function.Surjective e) :
    ∃ c : Module.Basis ι S U, (∀ i, c i = e (b i)) ∧
      ∀ x i, c.repr (e x) i = φ (b.repr x i) := by
  classical
  let d := Pi.basisFun S ι
  let t := d.constr S (fun i => e (b i))
  have onBasis (i : ι) : t (d i) = e (b i) := d.constr_basis S _ i
  have ev (x : V) : t (fun i => φ (b.repr x i)) = e x := by
    calc
      _ = ∑ i, φ (b.repr x i) • e (b i) := by
        simp [t, d, Module.Basis.constr_apply_fintype]
      _ = e (∑ i, b.repr x i • b i) := by simp only [map_sum, map_smulₛₗ]
      _ = e x := congrArg e (b.sum_repr x)
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨_,ev x⟩
  have hi : Function.Injective (b₀.equivFun ∘ t) :=
    Finite.injective_iff_surjective.mpr (b₀.equivFun.surjective.comp ht)
  let equiv := LinearEquiv.ofBijective t ⟨fun _ _ h => hi (congrArg b₀.equivFun h), ht⟩
  let c := d.map equiv
  refine ⟨c, onBasis, fun x i => ?_⟩
  rw [← ev x]
  change (d.map equiv).repr (equiv _) i = _
  simp [d]

/-- Trace is compatible with a finite-level action intertwining the
reduction of the lattice endomorphism. -/
theorem trace_of_finite_reduction (b : Module.Basis ι R V) (c : Module.Basis ι S U)
    (e : V →ₛₗ[φ] U) (onto : Function.Surjective e)
    (f : Module.End R V) (g : Module.End S U) (compat : ∀ x, e (f x) = g (e x)) :
    φ (LinearMap.trace R V f) = LinearMap.trace S U g := by
  obtain ⟨d,hd,coord⟩ := finite_reduction_basis b c e onto
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.trace_eq_matrix_trace S d]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, LinearMap.toMatrix_apply, hd, ← compat, coord]

end
end Fpt.MilneConstant.TateGraph
