import Fpt.References.RosenFunctionFieldFrobenius
import Fpt.References.RosenWeilEstimate

/-! Frobenius-prime extraction on the integral closure from a Weil
trace formula for a projective twist with a bounded affine complement. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial

variable (k L : Type*) [Field k] [Finite k] [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L] [IsGalois (RatFunc k) L]

/-- An explicit even degree suffices. The hypotheses are the middle
Weil eigenvalues, the projective point count, and the number of points
lost on passing to the affine integral model of the cover. -/
theorem prime_of_weil_trace {E Ω : Type*} [Field E] [Field Ω] [Finite E]
    [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    (σ : L ≃ₐ[RatFunc k] L) (bad : Polynomial k) (hb : bad≠0)
    {m properCount boundary : ℕ} (degree : Module.finrank k E=2*m)
    (A : Multiset ℂ) (absolute : ∀ z ∈ A, ‖z‖=Real.sqrt (Nat.card k))
    (trace : (properCount : ℂ)=(Nat.card k:ℂ)^(2*m)+1-(A.map (fun z => z^(2*m))).sum)
    (affine : properCount≤Nat.card (IntegralTwistedPoint k L E Ω σ)+boundary)
    (large : max 4 (coverDegree k L+A.card+bad.natDegree*coverDegree k L+boundary+2) ≤ m) :
    ∃ (P : Polynomial k) (M : Ideal (IntegralModel k L)), P.Monic ∧ Irreducible P ∧
      P.natDegree=Module.finrank k E ∧ ¬P∣bad ∧ M.IsMaximal ∧
      M.comap (algebraMap (Polynomial k) (IntegralModel k L))=Ideal.span {P} ∧
      M.comap (integralAction k L σ).toRingHom=M ∧ ∀ z : IntegralModel k L,
        Ideal.Quotient.mk M (integralAction k L σ z)=(Ideal.Quotient.mk M z)^(Nat.card k^P.natDegree) := by
  classical
  apply prime_of_twist_points k L (E:=E) (Ω:=Ω) σ bad hb
  have half : Module.finrank k E/2=m := by omega
  rw [half]
  have one : 1<Nat.card k := Finite.one_lt_card
  have lower := weil_curve_lower_even (Nat.card k) m properCount A absolute trace
  apply threshold_of_weil_lower one large
  omega

end
end Fpt.Rosen
