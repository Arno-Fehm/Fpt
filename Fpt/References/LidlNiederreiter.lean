import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.Finite.GaloisField

/-! Lidl–Niederreiter, Theorem 2.35, in the indexing needed for §2.7.
Mathlib proves the normal basis theorem. We identify its Galois indices
with inverse Frobenius powers in the specified order. -/
namespace Fpt
noncomputable section

theorem exists_inverseFrobeniusBasis (k L : Type*) [Field k] [Fintype k]
    [Field L] [Finite L] [Algebra k L] :
    ∃ (β : L) (b : Module.Basis (Fin (Module.finrank k L)) k L),
      ∀ j : Fin (Module.finrank k L), b j ^ (Fintype.card k ^ (j : ℕ)) = β := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  let e : Fin (Module.finrank k L) ≃ (L ≃ₐ[k] L) := Equiv.ofBijective
    (fun j => σ ^ (j : ℕ)) (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L)
  let b := IsGalois.normalBasis k L
  let e' := e.trans (Equiv.inv (L ≃ₐ[k] L))
  refine ⟨b 1, b.reindex e'.symm, fun j => ?_⟩
  rw [Module.Basis.reindex_apply]
  change b ((σ ^ (j : ℕ))⁻¹) ^ (Fintype.card k ^ (j : ℕ)) = b 1
  rw [IsGalois.normalBasis_apply]
  have hpow (a : L) : (σ ^ (j : ℕ)) a = a ^ (Fintype.card k ^ (j : ℕ)) := by
    rw [AlgEquiv.coe_pow]
    exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate k L j) a
  rw [← hpow]
  exact (σ ^ (j : ℕ)).apply_symm_apply _

end
end Fpt
