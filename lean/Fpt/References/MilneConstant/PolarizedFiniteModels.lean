import Fpt.References.MilneConstant.PolarizedImageCompactness
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.LinearAlgebra.StdBasis

/-! Finite quotient models recover a sublattice up to a single dyadic denominator. -/
namespace Fpt.MilneConstant.TateGraph
open scoped Pointwise
noncomputable section
local notation "R" => ℤ_[2]
variable {E : Type*} [AddCommGroup E] [Module R E] [Module.Finite R E] [Module.Free R E]

/-- Every integral submodule of endomorphisms is a compact family of maps.
Consequently finite quotient models suffice to realize a lattice up to
bounded index using one operator in the specified algebraic span. -/
theorem lattice_image_of_finite_models (L : Submodule R E)
    {I : Type*} [Finite I] (label : ℕ → I)
    (T : ℕ → Type*) [∀ n, AddCommGroup (T n)] [∀ n, Module R (T n)]
    (q : ∀ n, E →ₗ[R] T n) (v : ∀ n, T n →ₗ[R] E)
    (dual : ∀ n x, q n (v n x) = (2 : R)^n • x)
    (lattice : ∀ n, LinearMap.range (v n) = L ⊔ (2 : R)^n • (⊤ : Submodule R E))
    (H : Submodule R (Module.End R E))
    (models : ∀ m n, label m = label n → ∃ e : T m ≃ₗ[R] T n,
      (v n).comp (e.toLinearMap.comp (q m)) ∈ H) :
    ∃ (f : Module.End R E), f ∈ H ∧ LinearMap.range f ≤ L ∧
      ∃ r : ℕ, (2 : R)^r • L ≤ LinearMap.range f := by
  classical
  letI : TopologicalSpace E := moduleTopology R E
  have : IsModuleTopology R E := ⟨rfl⟩
  have : ContinuousAdd E := IsModuleTopology.toContinuousAdd R E
  let coord := (Module.finBasis R E).equivFun
  have : T2Space E := T2Space.of_injective_continuous coord.injective
    (IsModuleTopology.continuous_of_linearMap coord.toLinearMap)
  have : CompactSpace E := Module.Finite.compactSpace R E
  obtain ⟨d,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian H)
  let F (a : Fin d → R) : Module.End R E := ∑ i, a i • b i
  have cont : Continuous (fun z : (Fin d → R) × E => F z.1 z.2) := by
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply]
    apply continuous_finsetSum
    intro i _
    have c := IsModuleTopology.continuous_of_linearMap (b i)
    exact ((continuous_apply i).comp continuous_fst).smul (c.comp continuous_snd)
  obtain ⟨r, hr⟩ := lattice_approximations_of_finite_models L label T q v dual lattice H models
  obtain ⟨a,up,lo⟩ := exists_lattice_image_of_compact_approximations F cont L r (by
    intro n
    obtain ⟨f,hf,hu,hl⟩ := hr n
    rw [← hb] at hf
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hf
    exact ⟨a, (show F a = f from ha) ▸ And.intro hu hl⟩)
  refine ⟨F a, ?_, up, r, lo⟩
  rw [← hb]
  exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨a,rfl⟩
end
end Fpt.MilneConstant.TateGraph
