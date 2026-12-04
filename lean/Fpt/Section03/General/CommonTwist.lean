import Fpt.Section03.General.SelmerSurgery
import Mathlib.Tactic

/-! The common-twist induction in Proposition 3.11 and its characteristic
three application. One prime gives a transverse condition on the active
curve and a zero local cohomology group on its companion. -/
namespace Fpt.Selmer
noncomputable section
open Module
open scoped Pointwise

variable {k I T : Type*} [Field k] [Monoid T]
  {C : Bool → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
  {H : Bool → I → Type*} [∀ i v, AddCommGroup (H i v)] [∀ i v, Module k (H i v)]
  (loc : ∀ i v, C i →ₗ[k] H i v)
  (W : ∀ (_ : T) (i : Bool) (v : I), Submodule k (H i v))
  (α : ∀ i, C i)

/-- The particular local data that prime selection must supply to remove
one independent Selmer class. All four away and marked-place requirements
are conditions on the actual local images, not on their dimensions. -/
structure PrimeStep (τ : T) (i : Bool) (β : C i) (π : T) (v : I) : Prop where
  away : ∀ j w, w ≠ v → W (π*τ) j w = W τ j w
  transverse : Disjoint (W τ i v) (W (π*τ) i v)
  old_line : finrank k (W τ i v) = 1
  marked_zero : loc i v (α i) = 0
  other_nonzero : loc i v β ≠ 0
  companion_zero : Subsingleton (H (!i) v)

variable (B : ∀ i v, H i v →ₗ[k] H i v →ₗ[k] k) (hr : ∀ i, Reciprocity (loc i) (B i))
  (lag : ∀ τ i v y, (∀ z ∈ W τ i v, B i v y z=0) ↔ y ∈ W τ i v)

include B hr lag

/-- One common twist preserves both marked classes, drops the active
Selmer dimension by exactly one, and leaves the companion group unchanged. -/
theorem prime_step_effect {τ π : T} {i : Bool} {β : C i} {v : I}
    (s : PrimeStep loc W α τ i β π v) (hβ : β ∈ group (loc i) (W τ i))
    (hα : α i ∈ group (loc i) (W τ i)) [FiniteDimensional k (group (loc i) (W τ i))] :
    α i ∈ group (loc i) (W (π*τ) i) ∧
    finrank k (group (loc i) (W (π*τ) i)) + 1 = finrank k (group (loc i) (W τ i)) ∧
    group (loc (!i)) (W (π*τ) (!i)) = group (loc (!i)) (W τ (!i)) := by
  have line := eq_span_singleton_of_mem_of_finrank_eq_one s.old_line (mem_group.mp hβ v) s.other_nonzero
  have hm : (group (loc i) (W τ i)).map (loc i v) = W τ i v := by
    apply le_antisymm
    · rintro z ⟨a,ha,rfl⟩
      exact mem_group.mp ha v
    · rw [line]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨β,hβ,rfl⟩
  have he := surgery (hr i) (s.away i) (lag τ i) s.transverse hm.ge
  have hd := finrank_kernel (group (loc i) (W τ i)) (loc i v)
  rw [hm,s.old_line,←he] at hd
  have := s.companion_zero
  exact ⟨he ▸ ⟨hα,s.marked_zero⟩,hd,unchanged_at_zero (s.away (!i))⟩

/-- Iterating prime selection produces one twist for the pair, with each
Selmer group equal to its prescribed line. Neither ambient global H¹ is
assumed finite-dimensional. -/
theorem common_twist (finite : ∀ τ i, FiniteDimensional k (group (loc i) (W τ i)))
    (start : ∀ i, α i ∈ group (loc i) (W 1 i))
    (choosePrime : ∀ τ i (β : C i), (∀ j, α j ∈ group (loc j) (W τ j)) →
      β ∈ group (loc i) (W τ i) → β ∉ Submodule.span k {α i} →
      ∃ π v, PrimeStep loc W α τ i β π v) :
    ∃ τ : T, ∀ i, group (loc i) (W τ i) = Submodule.span k {α i} := by
  classical
  let S (τ : T) (i : Bool) := group (loc i) (W τ i)
  let total (τ : T) := finrank k (S τ false) + finrank k (S τ true)
  have go (n : ℕ) (τ : T) (hn : total τ=n) (marked : ∀ j, α j ∈ S τ j) :
      ∃ t : T, ∀ j, S t j = Submodule.span k {α j} := by
    induction n using Nat.strong_induction_on generalizing τ with
    | h n ih =>
      by_cases finished : ∀ j, S τ j = Submodule.span k {α j}
      · exact ⟨τ,finished⟩
      obtain ⟨i,hi⟩ := Classical.not_forall.mp finished
      have proper : ¬S τ i ≤ Submodule.span k {α i} := fun le =>
        hi (le_antisymm le ((Submodule.span_singleton_le_iff_mem _ _).mpr (marked i)))
      obtain ⟨β,hβ,indep⟩ := IsConcreteLE.not_le_iff_exists.mp proper
      obtain ⟨π,v,hv⟩ := choosePrime τ i β marked hβ indep
      let := finite τ i
      obtain ⟨ha,hd,he⟩ := prime_step_effect loc W α B hr lag hv hβ (marked i)
      change α i ∈ S (π*τ) i at ha
      change finrank k (S (π*τ) i) + 1 = finrank k (S τ i) at hd
      change S (π*τ) (!i) = S τ (!i) at he
      have hless : total (π*τ) < n := by
        rw [←hn]
        have same : finrank k (S (π*τ) (!i)) = finrank k (S τ (!i)) := by rw [he]
        cases i
        · change finrank k (S (π*τ) true) = finrank k (S τ true) at same
          unfold total
          omega
        · change finrank k (S (π*τ) false) = finrank k (S τ false) at same
          unfold total
          omega
      apply ih _ hless (π*τ) rfl
      intro j
      by_cases e : j=i
      · subst j; exact ha
      · have ej : j=(!i) := by cases i <;> cases j <;> simp_all
        rw [ej,he]
        exact marked _
  exact go _ 1 rfl start

end
end Fpt.Selmer
