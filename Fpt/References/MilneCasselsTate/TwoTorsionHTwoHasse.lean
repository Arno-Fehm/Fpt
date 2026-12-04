import Fpt.References.MilneCasselsTate.CyclicNormDivision
import Fpt.References.BrauerReciprocity.FunctionFieldHasse

/-! The everywhere locally trivial subgroup of H²(k(T),E[2]) vanishes.
Consequently, a locally trivial genus-one class admits a half in the global
Weil–Châtelet group. In `CyclicNormDivision`, the theorem
`sha_divisible_by_two_of_cyclic_hasse_norms` proves the division statement
given local-to-global detection of cyclic norms. This file supplies that input using
`Fpt.BrauerReciprocity.cyclicStageHasseNorm`. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.MilneConstant
open Fpt.MilneLocalEuler Fpt.MilneSelmer MulAction
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {k : Type} [Field k] [CharP k 3] [Finite k]

private theorem scalarHasse : FunctionFieldBrauerDetection k := by
  intro L _ _ _ _ _ c hc
  exact Fpt.BrauerReciprocity.brauer_zero_of_all_completions k L c hc

/-- Restriction to every completed place detects a class in H²(k(T),E[2]). -/
theorem twoTorsionHTwoHasse (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (z : torsionHTwo (Galois (RatFunc k)) (Points E (SeparableClosure (RatFunc k))) 2)
    (loc : ∀ p : Place k, restrictKummerObstruction E (inclusion p) 2 z = 0) : z = 0 :=
  twoTorsionHTwoHasse_of_brauer scalarHasse E z loc

theorem shaTorsionHTwo_subsingleton (a b : RatFunc k) (ha : a ≠ 0) :
    Subsingleton (shaTorsionHTwo a b 1) :=
  shaTorsionHTwo_subsingleton_of_brauer scalarHasse a b ha

/-- Every everywhere locally trivial Weil–Châtelet class is divisible by two
in the ambient Weil–Châtelet group. -/
theorem sha_divisible_by_two_in_weilChatelet (a b : RatFunc k) (ha : a ≠ 0) (x : shaGroup a b) :
    ∃ y : HOne (geometricCoboundary (shortModel a b)), (2 : ℕ) • y = x.val :=
  sha_divisible_by_two_of_cyclic_hasse_norms (by
    intro L _ _ _ _ _ E _ _ _
    exact Fpt.BrauerReciprocity.cyclicStageHasseNorm k L E) a b ha x

end
end Fpt.MilneCasselsTate
