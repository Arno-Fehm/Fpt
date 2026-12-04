import Fpt.References.MilneTate.CupCharacters
import Fpt.References.MilneTate.CupPermutation

/-! When all three nonzero points of order two are rational, the
elliptic Weil cup is the sum of the three ordinary character cups
obtained by evaluating against these points. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.MilneLocalEuler.Shapiro Fpt.PoonenStoll.Connecting
noncomputable section
variable {V G : Type*} [AddCommGroup V] [IsAddKleinFour V]

open scoped Classical in
private theorem wbit (x y : V) :
    signBit (weilTwo V x y) = if x=0 ∨ y=0 ∨ x=y then 0 else 1 :=
  weilTwo_apply _ _

theorem weil_as_three_products (r s t : V) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (covers : ∀ x : V, x=0 ∨ x=r ∨ x=s ∨ x=t)
    (x y : V) : signBit (weilTwo V x y) =
      signBit (weilTwo V x r) * signBit (weilTwo V y r) +
      signBit (weilTwo V x s) * signBit (weilTwo V y s) +
      signBit (weilTwo V x t) * signBit (weilTwo V y t) := by
  classical
  rcases covers x with h | h | h | h <;> rw [h] <;> rcases covers y with h' | h' | h' | h' <;>
    rw [h'] <;> simp [wbit,hr,hs,ht,hrs,hrt,hst,Ne.symm hrs,Ne.symm hrt,Ne.symm hst,
      show (1:ZMod 2)+1=0 by decide]

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [IsTopologicalAddGroup V] [DistribMulAction G V] [ContinuousSMul G V]

theorem weilCup_as_three_characters (r s t : V) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (covers : ∀ x : V, x=0 ∨ x=r ∨ x=s ∨ x=t)
    (fr : ∀ g : G, g • r = r) (fs : ∀ g : G, g • s = s) (ft : ∀ g : G, g • t = t)
    (z w : cocycles G V) (zr zs zt wr ws wt : Character G)
    (specz : ∀ g, (zr.toMul g).toAdd=signBit (weilTwo V (z.val g) r) ∧
      (zs.toMul g).toAdd=signBit (weilTwo V (z.val g) s) ∧ (zt.toMul g).toAdd=signBit (weilTwo V (z.val g) t))
    (specw : ∀ g, (wr.toMul g).toAdd=signBit (weilTwo V (w.val g) r) ∧
      (ws.toMul g).toAdd=signBit (weilTwo V (w.val g) s) ∧ (wt.toMul g).toAdd=signBit (weilTwo V (w.val g) t)) :
    cup11 (weilTwo V) weilTwo_equivariant (QuotientAddGroup.mk' _ z) (QuotientAddGroup.mk' _ w) =
      characterCup zr wr + characterCup zs ws + characterCup zt wt := by
  unfold characterCup
  rw [cup11_mk,cup11_mk,cup11_mk,cup11_mk,← map_add,←map_add]
  apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  change signBit (weilTwo V (z.val g) (g • w.val h)) =
    (zr.toMul g).toAdd*(wr.toMul h).toAdd + (zs.toMul g).toAdd*(ws.toMul h).toAdd +
    (zt.toMul g).toAdd*(wt.toMul h).toAdd
  rw [(specz g).1,(specz g).2.1,(specz g).2.2,(specw h).1,(specw h).2.1,(specw h).2.2]
  have fixed (u : V) (hu : g • u = u) :
      weilTwo V (g • w.val h) u = weilTwo V (w.val h) u := by
    calc
      _ = weilTwo V (g • w.val h) (g • u) := congrArg _ hu.symm
      _ = _ := weilTwo_equivariant g _ _
  rw [weil_as_three_products r s t hr hs ht hrs hrt hst covers, fixed r (fr g),fixed s (fs g),fixed t (ft g)]

end
end Fpt.MilneTate
