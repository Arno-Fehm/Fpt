import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-! Kösters' cyclic twist of a finite Galois function field. The fixed
field of the joint automorphism has the original full constant field,
and extending constants recovers the original compositum. -/
namespace Fpt.Kosters
noncomputable section
open Polynomial IntermediateField

/-- In an arbitrary extension of a finite field the elements satisfying
the constant-field Frobenius equation are precisely the original constants. -/
theorem fixed_by_frobenius {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L]
    (x : L) : x^(Nat.card k)=x ↔ ∃ a : k, algebraMap k L a=x := by
  classical
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  let q := Fintype.card k
  let f : Polynomial L := X^q-X
  let constants := Finset.univ.image (algebraMap k L)
  have nonzero : f≠0 := FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card
  have root (y : L) : y ∈ f.roots.toFinset ↔ y^q=y := by
    simp [f,Polynomial.mem_roots nonzero,Polynomial.IsRoot,sub_eq_zero]
  have sub : constants ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    rw [root,←map_pow,FiniteField.pow_card]
  have eq : constants=f.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective _ (algebraMap k L).injective,Finset.card_univ]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq
      (FiniteField.X_pow_card_sub_X_natDegree_eq L Fintype.one_lt_card))
  rw [←root,←eq]
  simp [constants]

variable {k K L T : Type*} [Field k] [Finite k] [Field K] [Field L] [Algebra K L]

/-- This is the fixed-field construction of the function field of the twist. -/
abbrev twistField (σ : L ≃ₐ[K] L) : IntermediateField K L :=
  fixedField (Subgroup.zpowers σ)

/-- When the joint automorphism acts by Frobenius on all algebraic
constants, the twist has full constant field exactly the base field. -/
theorem twist_full_constants [Algebra k L] (σ : L ≃ₐ[K] L)
    (action : ∀ x : L, IsAlgebraic k x → σ x=x^(Nat.card k))
    {x : L} (fixed : x∈twistField σ) (algebraic : IsAlgebraic k x) :
    ∃ a : k, algebraMap k L a=x := by
  apply (fixed_by_frobenius x).mp
  exact (action x algebraic).symm.trans ((mem_fixedField_iff _ _).mp fixed σ (Subgroup.mem_zpowers σ))

/-- Faithful action on the constants suffices to recover the compositum
on extending constants back. -/
theorem twist_sup_of_faithful [FiniteDimensional K L] [IsGalois K L] (σ : L ≃ₐ[K] L)
    (C : IntermediateField K L)
    (faithful : ∀ τ ∈ Subgroup.zpowers σ, (∀ x ∈ C, τ x=x) → τ=1) :
    twistField σ ⊔ C=⊤ := by
  have trivial : (twistField σ ⊔ C).fixingSubgroup=⊥ := by
    rw [fixingSubgroup_sup,fixingSubgroup_fixedField]
    apply eq_bot_iff.mpr
    intro τ hτ
    exact Subgroup.mem_bot.mpr (faithful τ hτ.1 ((mem_fixingSubgroup_iff C τ).mp hτ.2))
  calc
    _ = fixedField (twistField σ ⊔ C).fixingSubgroup := (IsGalois.fixedField_fixingSubgroup _).symm
    _ = ⊤ := by rw [trivial,fixedField_bot]

/-- For the constant extension of degree equal to the order of the
joint automorphism, its cyclic group acts faithfully on the added
constants and the compositum is therefore recovered. -/
theorem twist_extend_constants [FiniteDimensional K L] [IsGalois K L]
    [Field T] [Finite T] [Algebra k T] (j : T →+* L) (σ : L ≃ₐ[K] L)
    (degree : orderOf σ=Module.finrank k T)
    (action : ∀ a : T, σ (j a) = j (a^(Nat.card k))) :
    twistField σ ⊔ IntermediateField.adjoin K (Set.range j)=⊤ := by
  classical
  let := Fintype.ofFinite k
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic k T
  have iter (n : ℕ) (a : T) : (σ^n) (j a)=j ((f^n) a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,ih,action]
      rw [Nat.card_eq_fintype_card]
      rfl
  apply twist_sup_of_faithful
  intro τ hτ trivial
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hτ)
  have identity : f^n=1 := by
    ext a
    apply j.injective
    rw [← iter]
    exact trivial (j a) (IntermediateField.subset_adjoin K _ ⟨a,rfl⟩)
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [degree,← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k T]
  exact orderOf_dvd_iff_pow_eq_one.mpr identity

end
end Fpt.Kosters
