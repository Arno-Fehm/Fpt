import Fpt.References.MilneConstant.TateGraphIsogenies
import Fpt.References.MilneConstant.TateGraphCompact
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.Padics.ProperSpace

/-! The limiting graph endomorphism from a finite family of algebraic
endomorphisms. All topology is the ordinary two-adic topology in a finite
integral Tate basis. -/
namespace Fpt.MilneConstant.TateGraph
open AddCommGroup
open scoped Pointwise
noncomputable section
local notation "R" => ℤ_[2]
variable {J E : Type*} [AddCommGroup J] [AddCommGroup E]
variable {I O D : Type*} [Fintype I] [Fintype O] [Fintype D]

private theorem continuous_pi_linear (f : (I → R) →ₗ[R] (O → R)) : Continuous f := by
  have repr (x : I → R) : f x = ∑ i, x i • f (Pi.basisFun R I i) := by
    calc f x = f (∑ i, (Pi.basisFun R I).repr x i • Pi.basisFun R I i) :=
           congrArg f ((Pi.basisFun R I).sum_repr x).symm
         _ = _ := by simp [Pi.basisFun_repr]
  rw [show (f : (I→R)→(O→R))=(fun x => ∑ i, x i • f (Pi.basisFun R I i)) from funext repr]
  fun_prop

def graphDifference (u : T J →ₗ[R] T E) : T (J×E) →ₗ[R] T E :=
  tateModule.map (AddMonoidHom.snd J E) - u.comp (tateModule.map (AddMonoidHom.fst J E))

theorem mem_reverse_iff_difference (u : T J →ₗ[R] T E) (n : ℕ) (t : T (J×E)) :
    t∈LinearMap.range (tateModule.map (reverse u n)) ↔ (graphDifference u t).1 n=0 := by
  rw [reverse,mem_range_graphQuotient_iff]
  change _ ↔ (t.1 n).2-(u (tateModule.map (AddMonoidHom.fst J E) t)).1 n=0
  exact eq_comm.trans sub_eq_zero.symm

private theorem coord_zero_iff {M : Type*} [AddCommGroup M] (t : T M) (n : ℕ) :
    t.1 n=0 ↔ ∃ z : T M, (2:R)^n • z=t := by
  have k : t.1 n=0 ↔ t∈(tateModule.toTorsionBy 2 M n).ker :=
    ⟨fun h => AddMonoidHom.mem_ker.mpr (Subtype.ext h),
      fun h => congrArg Subtype.val (AddMonoidHom.mem_ker.mp h)⟩
  rw [k,tateModule.ker_toTorsionBy]
  change t∈(2:R)^n • (⊤ : Submodule R (T M)) ↔ _
  simp only [Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]

private def lattice (b : T (J×E) ≃ₗ[R] (I → R)) (u : T J →ₗ[R] T E) (n : ℕ) : Set (I → R) :=
  {x | b.symm x∈LinearMap.range (tateModule.map (reverse u n))}

private theorem lattice_closed (b : T (J×E) ≃ₗ[R] (I → R)) (c : T E ≃ₗ[R] (O → R))
    (u : T J →ₗ[R] T E) (n : ℕ) : IsClosed (lattice b u n) := by
  let d := c.toLinearMap.comp ((graphDifference u).comp b.symm.toLinearMap)
  have eq : lattice b u n = d ⁻¹' Set.range (fun x : O → R => (2:R)^n • x) := by
    ext x; change b.symm x∈LinearMap.range (tateModule.map (reverse u n)) ↔ ∃ y, (2:R)^n • y=d x
    rw [mem_reverse_iff_difference,coord_zero_iff]
    constructor
    · rintro ⟨y,hy⟩; exact ⟨c y,by rw [← map_smul,hy]; rfl⟩
    · rintro ⟨y,hy⟩
      refine ⟨c.symm y,c.injective ?_⟩
      rw [map_smul,c.apply_symm_apply]; exact hy
  rw [eq]
  have cont : Continuous (fun x : O→R => (2:R)^n • x) := by fun_prop
  exact (isCompact_range cont).isClosed.preimage (continuous_pi_linear d)

private theorem lattice_decreasing (b : T (J×E) ≃ₗ[R] (I → R)) (u : T J →ₗ[R] T E) :
    Antitone (lattice b u) := by
  apply antitone_nat_of_succ_le
  intro n x hx
  exact (mem_reverse_iff_difference _ _ _).mpr (by
    have h := (mem_reverse_iff_difference _ _ _).mp hx
    exact ((tateModule.zsmul_coe_succ (graphDifference u (b.symm x)) n).symm.trans
      ((congrArg ((2:ℤ) • ·) h).trans (smul_zero _))))

def combination (gens : D → AddMonoid.End (J×E)) (a : D → R) : Module.End R (T (J×E)) :=
  ∑ i, a i • tateModule.map (gens i)

private theorem combination_continuous (b : T (J×E) ≃ₗ[R] (I → R)) (gs : D → AddMonoid.End (J×E)) :
    Continuous (fun z : (D → R) × (I → R) => b (combination gs z.1 (b.symm z.2))) := by
  let g (i : D) := b.toLinearMap.comp ((tateModule.map (gs i)).comp b.symm.toLinearMap)
  have eq (z : (D→R)×(I→R)) : b (combination gs z.1 (b.symm z.2))=∑ i, z.1 i • g i z.2 := by
    simp [combination,g,LinearMap.sum_apply]
  simp_rw [eq]
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul ((continuous_pi_linear (g i)).comp continuous_snd)

/-- Tate's compactness step for arbitrary source and target Tate modules.
A finite set of quotient isomorphism types and finite algebraic generators
produce a single algebraic two-adic combination whose rational image is
the graph. The `2^m` in the lower inclusion is independent of the vector. -/
theorem limiting_graph {ι : Type*} [Finite ι] (label : ℕ → ι)
    (b : T (J×E) ≃ₗ[R] (I → R)) (c : T E ≃ₗ[R] (O → R)) (gs : D → AddMonoid.End (J×E))
    (u : T J →ₗ[R] T E)
    (models : ∀ {m n}, label m=label n → ∃ e : Q u m ≃+ Q u n, ∃ a : D→R,
      tateModule.map (throughQuotient u e)=combination gs a) :
    ∃ (m : ℕ) (a : D→R),
      (∀ t, graphDifference u (combination gs a t)=0) ∧
      ∀ t : T (J×E), graphDifference u t=0 → (2:ℤ)^m • t∈LinearMap.range (combination gs a) := by
  let H : Set (AddMonoid.End (J×E)) := {g | ∃ a : D→R, tateModule.map g=combination gs a}
  obtain ⟨m,hm⟩ := uniform_graph_approximations u label H models
  let U (a : D→R) (x : I→R) := b (combination gs a (b.symm x))
  let B : Set (I→R) := {x | ∃ t : T (J×E), graphDifference u t=0 ∧ b ((2:ℤ)^m • t)=x}
  have approx (N : ℕ) : ∃ a, Set.range (U a)⊆lattice b u N ∧ B⊆Set.range (U a) := by
    obtain ⟨n,hn,g,⟨a,ha⟩,up,down⟩ := hm N
    refine ⟨a,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      apply lattice_decreasing b u hn
      change b.symm (b (combination gs a (b.symm x))) ∈ LinearMap.range (tateModule.map (reverse u n))
      rw [b.symm_apply_apply,←ha]
      exact up ⟨_,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      have h := down t ((mem_reverse_iff_difference _ _ _).mpr (by rw [ht];rfl))
      rw [ha] at h
      obtain ⟨y,hy⟩ := h
      exact ⟨b y,by change b (combination gs a (b.symm (b y)))=_; rw [b.symm_apply_apply,hy]⟩
  obtain ⟨a,up,down⟩ := compact_graph_image U (combination_continuous b gs) (lattice b u)
    (lattice_closed b c u) (lattice_decreasing b u) B approx
  refine ⟨m,a,?_,?_⟩
  · intro t
    apply Subtype.ext; funext n
    have h := Set.mem_iInter.mp (up ⟨b t,rfl⟩) n
    change b.symm (b (combination gs a (b.symm (b t)))) ∈ LinearMap.range (tateModule.map (reverse u n)) at h
    rw [b.symm_apply_apply,b.symm_apply_apply] at h
    exact (mem_reverse_iff_difference _ _ _).mp h
  · intro t ht
    obtain ⟨y,hy⟩ := down (show b ((2:ℤ)^m • t)∈B from ⟨t,ht,rfl⟩)
    exact ⟨b.symm y,b.injective hy⟩

end
end Fpt.MilneConstant.TateGraph
