import Nyll.AlgebraicCurves.FunctionFields.NormTrace.CompletionTraceSumSeparable

/-! Each embedding of a finite separable extension in a field over the
completion factors through a place above the base place. The factorization
comes from the semilocal tensor product, including at the infinite place. -/
namespace Fpt.MilneCasselsTate
open scoped TensorProduct AlgebraicCurve.Place
open scoped AlgebraicCurves.FunctionFields.Proofs.CompletionTraceSum_of_isSeparable
noncomputable section
attribute [local instance] Classical.decEq

private theorem factor_product {K D I : Type*} [Field K] [Field D] [Algebra K D]
    [Fintype I] {A : I → Type*} [∀ i, Field (A i)] [∀ i, Algebra K (A i)]
    (f : (∀ i, A i) →ₐ[K] D) :
    ∃ (i : I) (g : A i →ₐ[K] D), ∀ x, g (x i) = f x := by
  have one : ∑ i, Pi.single i (1 : A i) = (1 : ∀ i, A i) := Finset.univ_sum_single _
  obtain ⟨i, hi⟩ : ∃ i, f (Pi.single i (1 : A i)) ≠ 0 := by
    by_contra! h
    have eq := congrArg f one
    simpa [map_sum, h] using eq
  have mult (x : ∀ j, A j) : x * Pi.single i 1 = Pi.single i (x i) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  have ei : f (Pi.single i (1 : A i)) = 1 := by
    have eq := congrArg f (mult (Pi.single i (1 : A i)))
    simp only [map_mul, Pi.single_eq_same] at eq
    exact mul_right_cancel₀ hi (eq.trans (one_mul _).symm)
  have value (x : ∀ j, A j) : f (Pi.single i (x i)) = f x := by
    rw [← mult, map_mul, ei, mul_one]
  let g : A i →ₐ[K] D := {
    toFun := fun a => f (Pi.single i a)
    map_one' := ei
    map_zero' := by simp
    map_add' := by intro a b; rw [Pi.single_add, map_add]
    map_mul' := by
      intro a b
      simpa only [Pi.mul_apply, Pi.single_eq_same, map_mul] using
        value (Pi.single i a * Pi.single i b)
    commutes' := fun a => (value (algebraMap K (∀ i, A i) a)).trans (f.commutes a) }
  exact ⟨i, g, value⟩

theorem exists_completion_embedding {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) {D : Type*} [Field D] [Algebra v.adicCompletion D]
    [Algebra K D] [IsScalarTower K v.adicCompletion D] (a : L →ₐ[K] D) :
    ∃ (w : v.fiber L) (j : w.val.adicCompletion →ₐ[v.adicCompletion] D),
      ∀ x : L, j (algebraMap L w.val.adicCompletion x) = a x := by
  let e := AlgebraicCurve.completionTensorEquiv (L := L) v
  let f := Algebra.TensorProduct.lift (Algebra.ofId v.adicCompletion D) a (fun x y => Commute.all _ _)
  obtain ⟨w, j, hj⟩ := factor_product (f.comp e.symm.toAlgHom)
  refine ⟨w, j, fun x => ?_⟩
  have eq := hj (e ((1 : v.adicCompletion) ⊗ₜ[K] x))
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.symm_apply_apply] at eq
  simpa [e, f, AlgebraicCurve.completionTensorEquiv_one_tmul] using eq

private theorem conjugate_embeddings {F E D : Type*} [Field F] [Field E] [Field D]
    [Algebra F E] [Algebra F D] [Normal F D] (a b : E →ₐ[F] D) :
    ∃ g : Gal(D/F), ∀ x, g (a x) = b x := by
  let e := a.equivFieldRange.symm.trans b.equivFieldRange
  refine ⟨e.liftNormal D, fun x => ?_⟩
  exact (e.liftNormal_commutes D (a.equivFieldRange x)).trans
    (congrArg (fun z : b.fieldRange => (z : D))
      (congrArg b.equivFieldRange (a.equivFieldRange.symm_apply_apply x)))

/-- Every orbit of embeddings into the local separable closure uses its own
place in the fiber. This inequality suffices for the diagonal image estimate. -/
theorem embedding_family_card_le_fiber {k K L D J : Type*} [Field k] [Field K] [Field L] [Field D]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) [Algebra v.adicCompletion D] [Normal v.adicCompletion D]
    [Algebra K D] [IsScalarTower K v.adicCompletion D]
    (emb : J → (L →ₐ[K] D))
    (separate : ∀ i j (g : Gal(D/v.adicCompletion)), (∀ x, g (emb i x) = emb j x) → i = j) :
    Nat.card J ≤ Nat.card (v.fiber L) := by
  choose w j hj using fun i => exists_completion_embedding v (emb i)
  apply Nat.card_le_card_of_injective (f := w)
  intro i l eq
  have compare {w₁ w₂ : v.fiber L} (h : w₁ = w₂)
      (f : w₁.val.adicCompletion →ₐ[v.adicCompletion] D) (g : w₂.val.adicCompletion →ₐ[v.adicCompletion] D) :
      ∃ s : Gal(D/v.adicCompletion), ∀ x : L,
        s (f (algebraMap L w₁.val.adicCompletion x)) = g (algebraMap L w₂.val.adicCompletion x) := by
    subst w₂
    obtain ⟨s, hs⟩ := conjugate_embeddings f g
    exact ⟨s, fun x => hs _⟩
  obtain ⟨s, hs⟩ := compare eq (j i) (j l)
  exact separate _ _ s (fun x => by rw [← hj i x, ← hj l x]; exact hs x)

theorem embedding_orbit_card_le_fiber {k K L D J : Type*} [Field k] [Field K] [Field L] [Field D]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) [Algebra v.adicCompletion D] [Normal v.adicCompletion D]
    [Algebra K D] [IsScalarTower K v.adicCompletion D]
    (orbit : (L →ₐ[K] D) → J) (onto : Function.Surjective orbit)
    (invariant : ∀ a b (g : Gal(D/v.adicCompletion)), (∀ x, g (a x) = b x) → orbit a = orbit b) :
    Nat.card J ≤ Nat.card (v.fiber L) := by
  choose emb he using onto
  exact embedding_family_card_le_fiber v emb fun i j g h =>
    (he i).symm.trans ((invariant _ _ g h).trans (he j))

end
end Fpt.MilneCasselsTate
