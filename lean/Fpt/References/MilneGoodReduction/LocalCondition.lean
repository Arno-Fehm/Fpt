import Fpt.References.MilneGoodReduction.KummerRestriction
import Fpt.References.MilneGoodReduction.LocalIndex
import Fpt.References.MilneGoodReduction.UnramifiedEvaluation

/-! Milne's good local condition for multiplication by two, over the finite
completions of a rational function field in characteristic three. -/

namespace Fpt.MilneGoodReduction
open Fpt.Kummer Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3] [Finite k] (ν : FinitePlace k)
local notation "K" => FieldAt (some ν : Place k)

/-- Inertia fixes all Kummer classes. Evaluation at an unramified generator
bounds their possible number from above, and reduction bounds the Kummer
image from below by the same number of rational two-torsion points. -/
theorem kummer_iff_unramified (E : WeierstrassCurve K) [E.IsElliptic]
    [E.HasGoodReduction (integers K)] (x : HOneTwo (geometricCoboundary E)) :
    x ∈ (forget (geometricCoboundary E)).ker ↔ TrivialOn (absoluteInertia ν) x := by
  have fixes := @absoluteInertia_fixes_two k _ _ _ ν E ‹E.HasGoodReduction (integers K)›
  have bounds := @finite_card_unramified_le k _ _ _ ν E fixes
  let d := geometricCoboundary E
  let : Finite {c : HOneTwo d // TrivialOn (absoluteInertia ν) c} := bounds.1
  apply iff_of_finite_bounds (fun c => c ∈ (forget d).ker) (TrivialOn (absoluteInertia ν))
    (Nat.card (torsionTwo (Points E K))) (kummer_trivial_on_inertia ν E) bounds.2 _ x
  intro h
  let : Finite (forget d).ker := h
  let : CharP K 3 := charP_of_injective_ringHom (inclusion (some ν : Place k)).injective 3
  exact card_rationalTwo_le_kummer ν E (reduction_kernel_two (Valued.v : Valuation K Γ) E)

end
end Fpt.MilneGoodReduction
