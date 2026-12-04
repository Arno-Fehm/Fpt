import Fpt.References.RosenChebotarevReduction
import Fpt.References.RosenHasseWeil

/-! The prescribed-Frobenius consequence of Rosen 9.13A used in Section 3. -/
namespace Fpt.Rosen

variable (k : Type) [Field k] [Finite k] (L : Type*) [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L]
  [IsGalois (RatFunc k) L]
  [Algebra L (SeparableClosure (RatFunc k))]
  [IsScalarTower (RatFunc k) L (SeparableClosure (RatFunc k))]

/-- Every Frobenius class occurs outside any prescribed finite set in
arbitrarily large degree. The action on algebraic constants determines
the allowed congruence class of those degrees. -/
theorem chebotarev_9_13A [Algebra k L] [IsScalarTower k (RatFunc k) L]
    (σ : L ≃ₐ[RatFunc k] L) (bad : Polynomial k) (hb : bad ≠ 0) (lower : ℕ) :
    ∃ v : FrobeniusPrime k L σ, lower ≤ v.polynomial.natDegree ∧ ¬ v.polynomial ∣ bad ∧
      (∀ z : L, IsAlgebraic k z → σ z = z^(Nat.card k^v.polynomial.natDegree)) ∧
      LocalFrobenius σ v.irreducible :=
  chebotarev_of_affine_weil_estimates k L affine_weil_estimates_from_library σ bad hb lower

end Fpt.Rosen
