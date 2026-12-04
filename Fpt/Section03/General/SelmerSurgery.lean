import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Section 3.1. Selmer groups as intersections of local conditions,
and the effect of a transverse change at a single place. -/
namespace Fpt.Selmer
noncomputable section
open Module

variable {k I C : Type*} [Field k] [AddCommGroup C] [Module k C]
  {H : I → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module k (H v)]

/-- Global classes whose localizations belong to the specified local images. -/
def group (loc : ∀ v, C →ₗ[k] H v) (W : ∀ v, Submodule k (H v)) : Submodule k C :=
  ⨅ v, (W v).comap (loc v)

@[simp] theorem mem_group {loc : ∀ v, C →ₗ[k] H v} {W : ∀ v, Submodule k (H v)} {x : C} :
    x ∈ group loc W ↔ ∀ v, loc v x ∈ W v := by simp [group,Submodule.mem_iInf]

/-- The global reciprocity law for the local pairings includes finiteness
of their support and vanishing of their sum on every pair of global classes. -/
def Reciprocity (loc : ∀ v, C →ₗ[k] H v) (B : ∀ v, H v →ₗ[k] H v →ₗ[k] k) : Prop :=
  ∀ x y, ∃ s : Finset I, (∀ v ∉ s, B v (loc v x) (loc v y) = 0) ∧
    ∑ v ∈ s, B v (loc v x) (loc v y) = 0

theorem Reciprocity.at_one {loc : ∀ v, C →ₗ[k] H v} {B : ∀ v, H v →ₗ[k] H v →ₗ[k] k}
    (hr : Reciprocity loc B) (v : I) (x y : C)
    (h : ∀ j ≠ v, B j (loc j x) (loc j y) = 0) : B v (loc v x) (loc v y) = 0 := by
  classical
  obtain ⟨s,hs,hz⟩ := hr x y
  by_cases hv : v ∈ s
  · rwa [Finset.sum_eq_single_of_mem v hv (fun j _ hj => h j hj)] at hz
  · exact hs v hv

/-- Lemma 3.4. Orthogonality at all other places, global reciprocity,
and the old local image being its own orthogonal identify the new Selmer
group with the kernel of localization on the old one. -/
theorem surgery {loc : ∀ v, C →ₗ[k] H v} {B : ∀ v, H v →ₗ[k] H v →ₗ[k] k}
    (hr : Reciprocity loc B) {W W' : ∀ v, Submodule k (H v)} {v : I}
    (away : ∀ j ≠ v, W' j = W j)
    (lag : ∀ j y, (∀ z ∈ W j, B j y z = 0) ↔ y ∈ W j)
    (transverse : Disjoint (W v) (W' v))
    (onto : W v ≤ (group loc W).map (loc v)) :
    group loc W' = group loc W ⊓ (loc v).ker := by
  ext x
  constructor
  · intro hx
    have hnew := mem_group.mp hx
    have hW : loc v x ∈ W v := by
      apply (lag v _).mp
      intro z hz
      obtain ⟨y,hy,rfl⟩ := onto hz
      apply hr.at_one v
      intro j hj
      exact (lag j _).mpr ((away j hj) ▸ hnew j) _ (mem_group.mp hy j)
    have zero := Submodule.disjoint_def.mp transverse _ hW (hnew v)
    refine ⟨mem_group.mpr (fun j => ?_),zero⟩
    by_cases hj : j = v
    · subst j
      exact hW
    · exact (away j hj) ▸ hnew j
  · rintro ⟨hx,hv⟩
    apply mem_group.mpr
    intro j
    by_cases hj : j = v
    · subst j
      rw [LinearMap.mem_ker.mp hv]
      exact (W' _).zero_mem
    · rw [away j hj]
      exact mem_group.mp hx j

/-- Rank-nullity on the old Selmer group gives the exact dimension drop,
even when the ambient space of global cohomology classes is infinite-dimensional. -/
theorem finrank_kernel {D : Type*} [AddCommGroup D] [Module k D]
    (S : Submodule k C) [FiniteDimensional k S] (l : C →ₗ[k] D) :
    finrank k (S ⊓ l.ker : Submodule k C) + finrank k (S.map l) = finrank k S := by
  let f := l.domRestrict S
  have hker : f.ker = ((S ⊓ l.ker : Submodule k C).submoduleOf S) := by
    ext x
    change l x.val = 0 ↔ x.val ∈ S ∧ l x.val = 0
    simp [x.property]
  have hdim := (Submodule.submoduleOfEquivOfLe (show S ⊓ l.ker ≤ S from inf_le_left)).finrank_eq
  rw [←hker] at hdim
  have hrange : f.range = S.map l := by
    ext x
    exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩
  rw [←hdim,←hrange,add_comm]
  exact f.finrank_range_add_finrank_ker

theorem unchanged_at_zero {loc : ∀ v, C →ₗ[k] H v} {W W' : ∀ v, Submodule k (H v)}
    {v : I} (away : ∀ j ≠ v, W' j = W j) [Subsingleton (H v)] :
    group loc W' = group loc W := by
  congr 1
  funext j
  by_cases hj : j=v
  · subst j
    exact Subsingleton.elim _ _
  · exact away j hj

end
end Fpt.Selmer
