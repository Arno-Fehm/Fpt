import Fpt.References.RosenAffineWeil
import Fpt.References.RosenChebotarevCore
import Fpt.References.RosenTwistModel
import Fpt.References.RosenTwistPointCount

/-! Reduction of Rosen's prescribed-Frobenius statement to the
Hasse–Weil estimate for affine curves over finite fields. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial

variable (k : Type) [Field k] [Finite k] (L : Type*) [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L]
  [IsGalois (RatFunc k) L] [Algebra k L] [IsScalarTower k (RatFunc k) L]
  [Algebra L (SeparableClosure (RatFunc k))]
  [IsScalarTower (RatFunc k) L (SeparableClosure (RatFunc k))]

set_option maxHeartbeats 1200000 in
/-- Hasse–Weil on a single affine twist supplies the uniform point
counts for the degrees where the prescribed Frobenius can occur. -/
theorem chebotarev_of_affine_weil_estimates (hw : AffineWeilEstimates)
    (σ : Gal(L/RatFunc k)) (bad : Polynomial k) (hbad : bad ≠ 0) (lower : ℕ) :
    ∃ v : FrobeniusPrime k L σ, lower ≤ v.polynomial.natDegree ∧ ¬ v.polynomial ∣ bad ∧
      (∀ z : L, IsAlgebraic k z → σ z = z^(Nat.card k^v.polynomial.natDegree)) ∧
      LocalFrobenius σ v.irreducible := by
  obtain ⟨E, _, _, _, A, _, _, _, _, dim, geom, points⟩ := exists_affine_twist_model.{_,0} σ
  obtain ⟨betti, boundary, count⟩ := affine_weil_estimates_apply hw E A dim geom
  obtain ⟨v, large, avoid, constants⟩ := frobenius_prime_of_weil_estimate k L σ bad hbad lower (by
    refine ⟨betti * Nat.card E, boundary, fun limit => ?_⟩
    obtain ⟨E', _, _, _, _, _, degree, largeDegree⟩ :=
      exists_progression_extension (k:=k) (E:=E) (orderOf σ) limit (isOfFinOrder_of_finite σ).orderOf_pos
    obtain ⟨Ω, _, _, _, _, ⟨embed⟩⟩ := points E' ⟨limit, degree⟩
    let : Finite (IntegralTwistedPoint k L E' Ω σ) := finite_integral_twistedPoints σ
    have less : Nat.card (A →ₐ[E] E') ≤ Nat.card (IntegralTwistedPoint k L E' Ω σ) :=
      Nat.card_le_card_of_injective embed embed.injective
    have bound : Nat.card E ^ Module.finrank E E' + 1 ≤ Nat.card (IntegralTwistedPoint k L E' Ω σ) +
        betti * Nat.card E ^ (Module.finrank E E'/2+1) + boundary :=
      (count E').trans (Nat.add_le_add_right (Nat.add_le_add_right less _) _)
    exact ⟨E', Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, largeDegree, weil_lower_in_tower (k:=k) (E:=E) bound⟩)
  exact ⟨v, large, avoid, constants, v.localFrobenius⟩

end
end Fpt.Rosen
