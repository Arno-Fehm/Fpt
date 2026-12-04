import Fpt.References.MilneCasselsTate.ThetaSelmerLocal
import Fpt.References.BrauerReciprocity.FunctionFieldHasse

/-! A locally soluble two-covering of the characteristic-three short
curve over k(T) has zero global period-index obstruction. -/
namespace Fpt.MilneCasselsTate.Theta
open Fpt.EllipticGalois Fpt.Kummer Fpt.CharThree Fpt.PoonenStoll
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] [Finite k] {a b : RatFunc k} (ha : a ≠ 0)
variable [(shortModel a b).IsElliptic]

/-- Every class in the manuscript's 2-Selmer group has zero theta
obstruction, including at the infinite place. -/
theorem periodIndexObstruction_selmer (x : selmerGroup a b ha) : periodIndexObstruction ha x.val = 0 := by
  apply Fpt.BrauerReciprocity.brauer_zero_of_all_completions k (RatFunc k)
  exact periodIndexObstruction_selmer_local ha x

end
end Fpt.MilneCasselsTate.Theta
