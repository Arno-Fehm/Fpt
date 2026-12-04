import Fpt.References.MilneConstant.TateGraphCompact
import Fpt.References.MilneConstant.TatePolarizedLattice
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat

/-! Passing from approximations to an arbitrary sublattice to a single image. -/
namespace Fpt.MilneConstant.TateGraph
open scoped Pointwise
noncomputable section
local notation "R" => ℤ_[2]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]

/-- In a finite dyadic module the congruence neighborhoods of any
submodule intersect in precisely that submodule. -/
theorem mem_of_all_lattice_congruences (L : Submodule R V) {v : V}
    (h : ∀ n : ℕ, v ∈ L ⊔ (2 : R)^n • (⊤ : Submodule R V)) : v ∈ L := by
  let I := IsLocalRing.maximalIdeal R
  have two : (2 : R) ∈ I := by
    rw [show I = Ideal.span {(2 : R)} from PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by simp)
  have hz : L.mkQ v ∈ ⨅ n : ℕ, I^n • (⊤ : Submodule R (V ⧸ L)) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    obtain ⟨l, hl, w, hw, eq⟩ := Submodule.mem_sup.mp (h n)
    obtain ⟨s, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    have zero : L.mkQ l = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hl
    rw [← eq, map_add, zero, zero_add, map_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow two n) trivial
  rw [I.iInf_pow_smul_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hz
  exact (Submodule.Quotient.mk_eq_zero L).mp hz

private theorem lattice_congruences_antitone (L : Submodule R V) :
    Antitone (fun n : ℕ => L ⊔ (2 : R)^n • (⊤ : Submodule R V)) := by
  apply antitone_nat_of_succ_le
  intro n
  apply sup_le_sup_left _ L
  intro v hv
  obtain ⟨s, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨(2 : R) • s, trivial, by rw [smul_smul, pow_succ]⟩

/-- In a repeated isomorphism class of polarized quotients, the first
quotient fixes a single denominator in the approximations at all later levels. -/
theorem lattice_approximations_of_finite_models (L : Submodule R V)
    {I : Type*} [Finite I] (label : ℕ → I)
    (T : ℕ → Type*) [∀ n, AddCommGroup (T n)] [∀ n, Module R (T n)]
    (q : ∀ n, V →ₗ[R] T n) (v : ∀ n, T n →ₗ[R] V)
    (dual : ∀ n x, q n (v n x) = (2 : R)^n • x)
    (lattice : ∀ n, LinearMap.range (v n) = L ⊔ (2 : R)^n • (⊤ : Submodule R V))
    (H : Set (Module.End R V))
    (models : ∀ m n, label m = label n → ∃ e : T m ≃ₗ[R] T n,
      (v n).comp (e.toLinearMap.comp (q m)) ∈ H) :
    ∃ r : ℕ, ∀ N : ℕ, ∃ f ∈ H,
      LinearMap.range f ≤ L ⊔ (2 : R)^N • (⊤ : Submodule R V) ∧
      (2 : R)^r • L ≤ LinearMap.range f := by
  obtain ⟨i,hi⟩ := Finite.exists_infinite_fiber label
  have inf : (label ⁻¹' ({i} : Set I)).Infinite := Set.infinite_coe_iff.mp hi
  obtain ⟨m,hm⟩ := inf.nonempty
  refine ⟨m, fun N => ?_⟩
  obtain ⟨n,hn,lt⟩ := not_bddAbove_iff.mp inf.not_bddAbove N
  obtain ⟨e,he⟩ := models m n ((show label m = i from hm).trans (show label n = i from hn).symm)
  refine ⟨_,he,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    apply lattice_congruences_antitone L lt.le
    change _ ∈ L ⊔ (2 : R)^n • (⊤ : Submodule R V)
    rw [← lattice n]
    exact ⟨_, rfl⟩
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have mem : s ∈ LinearMap.range (v n) := by
      rw [lattice]
      exact (show L ≤ L ⊔ (2 : R)^n • (⊤ : Submodule R V) from le_sup_left) hs
    obtain ⟨y,rfl⟩ := mem
    refine ⟨v m (e.symm y), ?_⟩
    change v n (e (q m (v m (e.symm y)))) = _
    rw [dual, map_smul, e.apply_symm_apply, map_smul]

/-- A compact family of integral endomorphisms approximating the
subspace modulo every power of two contains one whose image is inside
the lattice and contains the prescribed fixed multiple of it. -/
theorem exists_lattice_image_of_compact_approximations
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [ContinuousAdd V] [ContinuousSMul R V]
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (F : P → Module.End R V)
    (cont : Continuous (fun z : P × V => F z.1 z.2)) (L : Submodule R V) (r : ℕ)
    (h : ∀ n : ℕ, ∃ p, LinearMap.range (F p) ≤ L ⊔ (2 : R)^n • (⊤ : Submodule R V) ∧
      (2 : R)^r • L ≤ LinearMap.range (F p)) :
    ∃ p, LinearMap.range (F p) ≤ L ∧ (2 : R)^r • L ≤ LinearMap.range (F p) := by
  let C (n : ℕ) := L ⊔ (2 : R)^n • (⊤ : Submodule R V)
  have closed (n) : IsClosed (C n : Set V) :=
    (Submodule.isCompact_of_fg (IsNoetherian.noetherian (C n))).isClosed
  have mono : Antitone (fun n => (C n : Set V)) := by
    exact fun _ _ h => lattice_congruences_antitone L h
  obtain ⟨p,hp,low⟩ := compact_graph_image (fun p x => F p x) cont _ closed mono
    ((2 : R)^r • L : Submodule R V) h
  exact ⟨p, fun v hv => mem_of_all_lattice_congruences L (Set.mem_iInter.mp (hp hv)), low⟩
end
end Fpt.MilneConstant.TateGraph
