import Fpt.Section03.CharThree.RamifiedTransversality
import Fpt.Section03.CharThree.NativeSurgery

/-! Ramified transversality in the local conditions of the actual Selmer surgery. -/
namespace Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3]

theorem pulledKummer_ramified_of_units (P : Place k) {a t s : RatFunc k} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (ram : P.val (s/t)=WithZero.exp (-1:ℤ)) (aunit : P.val a=1) (tunit : P.val t=1) :
    Disjoint (twistKummer a t P) (pulledKummer ha ht hs P) :=
  Submodule.disjoint_def.mpr fun x hx hy => mappedKummer_ramified_of_units P ha ht hs ram aunit tunit x hx hy

end
end Fpt.CharThree
