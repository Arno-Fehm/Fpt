import Fpt.References.MilneConstant.Restriction
import Fpt.References.MilneConstant.LocalUpstairs

/-! Finiteness of two-primary Sha descends from the vanishing of the
two-adic Tate module of the splitting field's actual local kernels. The
kernels include all places of the splitting field above infinity. -/

namespace Fpt.MilneConstant
open Fpt.CharThree AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq

variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k
local notation "Sg" => SeparableClosure F
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

theorem finite_primarySha_of_locallyTrivialUpstairs_tate (a b : F) (ha : a ≠ 0)
    [Finite (selmerGroup a b ha)] (L : FiniteGaloisIntermediateField F Sg)
    [Algebra k L] [IsScalarTower k F L]
    [Subsingleton (tateModule 2 (locallyTrivialUpstairs a b L))] : Finite (primarySha a b) := by
  apply finite_primarySha_of_upstairs_tate a b ha L (locallyTrivialUpstairs a b L)
  intro x
  exact AddSubgroup.mem_iInf.mpr fun w => AddSubgroup.mem_iInf.mpr fun j =>
    upstairsLocalisation_restrict_eq_zero (L := L) (w := w) j (shortModel a b) x.1.1
      (AddSubgroup.mem_iInf.mp x.1.2 (basePlace w))

end
end Fpt.MilneConstant
