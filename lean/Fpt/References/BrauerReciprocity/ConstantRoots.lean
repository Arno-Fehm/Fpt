import Fpt.References.BrauerReciprocity.ConstantFrobeniusClass

/-! The finite constants generate a constant stage. Consequently its
image in another field, and the restriction of an automorphism to it,
can both be tested on roots of a single polynomial. -/
namespace Fpt.BrauerReciprocity
open FunctionField IntermediateField
noncomputable section
variable (k K : Type) [Field k] [Finite k] [Field K]
  [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

omit [Finite k] in
theorem card_rational_constants :
    Nat.card (algebraicClosure k (RatFunc k)) = Nat.card k := by
  let j := algebraMap k (algebraicClosure k (RatFunc k))
  apply Nat.card_congr (Equiv.ofBijective j ⟨j.injective,?_⟩).symm
  intro f
  obtain ⟨c,hc⟩ : ∃ c : k, (f : RatFunc k) = RatFunc.C c := by
    by_contra h
    exact (f.val.transcendental_of_ne_C h) f.property.isAlgebraic
  exact ⟨c,Subtype.ext hc.symm⟩

private local instance full_constants_finite : Finite (algebraicClosure k K) := by
  let : Algebra.EssFiniteType k K := essFiniteType k K
  exact FieldTheory.finite_algebraicClosure_of_finite_base k K

private theorem fixed_constant (n : ℕ) [NeZero n] (c : finiteConstantsInClosure
    (algebraicClosure k K) (SeparableClosure K) n) :
    c ^ (Nat.card (algebraicClosure k K) ^ n) = c := by
  let C := finiteConstantsInClosure (algebraicClosure k K) (SeparableClosure K) n
  let : Finite C := finite_finiteConstantsInClosure _ _ _
  letI : Fintype C := Fintype.ofFinite _
  have hcard : Nat.card C = Nat.card (algebraicClosure k K) ^ n := by
    rw [Module.natCard_eq_pow_finrank (K:=algebraicClosure k K) (V:=C),
      finrank_finiteConstantsInClosure]
  rw [← hcard,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card c

theorem constantStage_mapsTo_of_roots (n : ℕ) [NeZero n] {U : Type} [Field U] [Algebra K U]
    (j : SeparableClosure K →ₐ[K] U) (P : IntermediateField K U)
    (roots : ∀ x : U, x ^ (Nat.card (algebraicClosure k K) ^ n) = x → x ∈ P) :
    (fullConstantDegreeStage k K (SeparableClosure K) n).toIntermediateField.map j ≤ P := by
  let C := finiteConstantsInClosure (algebraicClosure k K) (SeparableClosure K) n
  change (adjoin K (C.toIntermediateField : Set (SeparableClosure K))).map j ≤ P
  rw [adjoin_map,adjoin_le_iff]
  rintro _ ⟨x,hx,rfl⟩
  apply roots
  exact (map_pow j _ _).symm.trans (congrArg (fun c : C => j (c : SeparableClosure K))
    (fixed_constant k K n ⟨x,hx⟩))

theorem eq_frobenius_pow_of_action_on_roots (n : ℕ) [NeZero n] (d : ℕ)
    (s : Gal(fullConstantDegreeStage k K (SeparableClosure K) n/K))
    (acts : ∀ x, x ^ (Nat.card (algebraicClosure k K) ^ n) = x →
      s x = x ^ (Nat.card (algebraicClosure k K) ^ d)) :
    s = fullConstantDegreeFrobenius k K (SeparableClosure K) n ^ d := by
  let : Algebra.EssFiniteType k K := essFiniteType k K
  let C := (finiteConstantsInClosure (algebraicClosure k K) (SeparableClosure K) n).toIntermediateField
  let j := constantEmbedding (K:=K) C
  apply AlgEquiv.coe_toAlgHom_injective
  apply algHom_ext_of_eq_adjoin K (s := (C : Set (SeparableClosure K))) rfl
  intro x hx
  let c : C := ⟨x,hx⟩
  change s (j c) = (fullConstantExtensionFrobenius (k:=k) C ^ d) (j c)
  rw [fullConstantExtensionFrobenius_pow_constant,map_pow]
  apply acts
  exact (map_pow j _ _).symm.trans (congrArg j (fixed_constant k K n c))

end
end Fpt.BrauerReciprocity
