import Fpt.References.MilneCasselsTate.ThetaLocalObstruction
import Fpt.References.MilneCasselsTate.ThetaCompletion

/-! The restrictions of the period-index obstruction vanish at every
actual completion of a locally soluble two-covering. -/
namespace Fpt.MilneCasselsTate.Theta
open Fpt.EllipticGalois Fpt.Kummer Fpt.CharThree Fpt.PoonenStoll
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0)
variable [(shortModel a b).IsElliptic]

theorem periodIndexObstruction_selmer_local (x : selmerGroup a b ha) (v : AlgebraicCurve.Place k (RatFunc k)) :
    Brauer.restriction (algebraMap (RatFunc k) v.adicCompletion) (periodIndexObstruction ha x.val) = 0 := by
  let e := forget (geometricCoboundary (shortModel a b)) x.val
  have hs : e ∈ shaGroup a b := AddSubgroup.mem_iInf.mpr
    ((mem_selmerGroup_iff_locally_trivial a b ha x.val).mp x.property)
  let y : shaGroup a b := ⟨e,hs⟩
  letI : CharP v.adicCompletion 3 := charP_of_injective_algebraMap (algebraMap (RatFunc k) v.adicCompletion).injective 3
  exact periodIndexObstruction_restrict_zero ha _ x.val (sha_local_curvePlace y v)

end
end Fpt.MilneCasselsTate.Theta
