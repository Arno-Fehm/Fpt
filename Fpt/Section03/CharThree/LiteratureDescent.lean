import Fpt.References.MilneConstant
import Fpt.References.MilneCasselsTate.RankOneComparison
import Fpt.Section03.CharThree.CommonTwist

/-! Isotriviality, restriction and the Cassels–Tate pairing discharge
the global obstruction once one twist gives both marked Selmer lines. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial
attribute [local instance] Classical.decEq FirstOrder.Ring.compatibleRingOfRing
variable {k : Type} [Field k] [Finite k] [CharP k 3]

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1700000

/-- Vanishing of the restricted two-primary Tate module on a splitting field
gives finiteness. The rank-one comparison then gives triviality. -/
theorem MarkedSelmerLine.finiteAlternatingSha_of_restricted_tate {a t : RatFunc k}
    (line : MarkedSelmerLine a t)
    (vanish : MilneConstant.HasPrimaryTateSplitting (t^2*a) (t^3*a)) :
    FiniteAlternatingSha a t := by
  let A := t^2*a
  let B := t^3*a
  have hA : A≠0 := mul_ne_zero (pow_ne_zero _ line.twist_ne_zero) line.smooth
  have hS : Finite (selmerGroup A B hA) := Nat.finite_of_card_ne_zero (line.card ▸ (by decide : (2:ℕ)≠0))
  have hF := (MilneConstant.hasPrimaryTateSplitting_iff A B hA).mp vanish
  let tr := MilneDuality.trivial_primary_of_rankOne_comparison A B hA line.card
  exact ⟨hF, 0, fun _ => rfl, fun x _ => tr.elim x 0⟩

/-- In the pole-predicate proof the quartic and the common twist are over
the prime field. Its constant-curve input is needed only for these lines. -/
theorem MarkedSelmerLine.finiteAlternatingSha {a t : RatFunc (ZMod 3)} (line : MarkedSelmerLine a t) :
    FiniteAlternatingSha a t :=
  line.finiteAlternatingSha_of_restricted_tate (MilneConstant.constant_tate_of_marked_quartic line)

/-- Given a common twist with marked Selmer lines, the finite-obstruction
argument gives the concrete pole predicate for all finite fields of
characteristic three. -/
theorem isPolePredicate_of_commonSelmerLines (surgery : CommonSelmerLines (ZMod 3)) :
    Fpt.IsPolePredicate 3 2 formula := by
  apply isPolePredicate_of_quartic_pair_points
  intro a w₁ w₂ pair
  obtain ⟨t,h₁,h₂⟩ := surgery a w₁ w₂ pair
  exact pair.commonTwistPoints_of_lines t h₁ h₂ h₁.finiteAlternatingSha h₂.finiteAlternatingSha

theorem polynomialRing_of_commonSelmerLines (surgery : CommonSelmerLines (ZMod 3)) :
    ∃ φ : FirstOrder.Language.ring.Formula (Fin 2), φ.IsExistential ∧
      ∀ (k : Type) [Field k] [Finite k] [CharP k 3] (x u : RatFunc k),
        φ.Realize ![x,u] ↔ InPolyRing x u := by
  apply MathlibLanguage.poleReduction (ℓ := 2) (Φ := formula.toMathlib)
  exact MathlibLanguage.isPolePredicate_toMathlib_iff.mpr (isPolePredicate_of_commonSelmerLines surgery)

end
end Fpt.CharThree
