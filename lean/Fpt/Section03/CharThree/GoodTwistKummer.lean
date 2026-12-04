import Fpt.References.MilneArithmeticDuality
import Fpt.Section03.CharThree.TwistInertia
import Fpt.Section03.CharThree.GoodReduction

/-! Both unit twists of a unit short model have the same local Kummer
condition, via their canonical identification on two-torsion. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.CompletedPlace Fpt.MilneDuality Fpt.Kummer
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "F" => RatFunc k
local instance place_char (P : Place k) : CharP (FieldAt P) 3 :=
  ((inclusion P).charP_iff_charP 3).mp inferInstance

theorem mappedTwist_kummer_iff_of_good (ν : FinitePlace k) {a t s : F}
    (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (gt : ((shortModel (t^2*a) (t^3*a)).map (inclusion (some ν))).HasGoodReduction (integers (FieldAt (some ν : Place k))))
    (gs : ((shortModel (s^2*a) (s^3*a)).map (inclusion (some ν))).HasGoodReduction (integers (FieldAt (some ν : Place k))))
    (x : localH (t^2*a) (t^3*a) (some ν)) :
    mappedTwistHOneTwo (inclusion (some ν)) ha ht hs x∈localKummer (s^2*a) (s^3*a) (some ν) ↔
      x∈localKummer (t^2*a) (t^3*a) (some ν) := by
  let P : Place k := some ν
  let W (r : F) := (shortModel (r^2*a) (r^3*a)).map (inclusion P)
  have ell (r : F) (hr : r≠0) : (W r).IsElliptic := by
    let : (shortModel (r^2*a) (r^3*a)).IsElliptic := shortModel_elliptic (mul_ne_zero (pow_ne_zero 2 hr) ha)
    exact inferInstanceAs ((shortModel (r^2*a) (r^3*a)).map (inclusion P)).IsElliptic
  let : (W s).HasGoodReduction (integers (FieldAt P)) := gs
  let : (W t).HasGoodReduction (integers (FieldAt P)) := gt
  let e := mappedTwistHOneTwo (inclusion P) ha ht hs
  exact (kummer_eq_unramified ν (W s) (ell s hs) (e x)).trans
    ((mappedTwist_trivialOn (inclusion P) (absoluteInertia ν) ha ht hs x).trans
      (kummer_eq_unramified ν (W t) (ell t ht) x).symm)

theorem mappedTwist_good_kummer_iff (ν : FinitePlace k) {a t s : F}
    (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (ua : Place.val (some ν : Place k) a=1) (ut : Place.val (some ν : Place k) t=1) (us : Place.val (some ν : Place k) s=1)
    (x : localH (t^2*a) (t^3*a) (some ν)) :
    mappedTwistHOneTwo (inclusion (some ν)) ha ht hs x∈localKummer (s^2*a) (s^3*a) (some ν) ↔
      x∈localKummer (t^2*a) (t^3*a) (some ν) := by
  let P : Place k := some ν
  have good (r : F) (ur : P.val r=1) :
      ((shortModel (r^2*a) (r^3*a)).map (inclusion P)).HasGoodReduction (integers (FieldAt P)) := by
    rw [shortTwist_map]
    exact unit_twist_goodReduction P ((value_inclusion P a).trans ua) ((value_inclusion P r).trans ur)
  exact mappedTwist_kummer_iff_of_good ν ha ht hs (good t ut) (good s us) x

end
end Fpt.CharThree
