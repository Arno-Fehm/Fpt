import Fpt.References.MilneTate.CupTwo
import Fpt.References.MilneLocalEuler.PermutationSplittingHOne

/-! The symmetric form on a permutation module is the ordinary dot
product. On the three nonzero points of an elementary group of order
four, its two perpendicular summands carry multiplication of bits
and the two-Weil pairing, respectively. -/

namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
noncomputable section

variable {G X V : Type*} [Group G]

def signBit : MuTwo →+ ZMod 2 := AddMonoidHom.id (ZMod 2)

def permutationDot (X : Type*) [Fintype X] : Functions X →+ Functions X →+ MuTwo where
  toFun f := {
    toFun := fun t => ∑ x, f x * t x
    map_zero' := by change (∑ x, f x * 0) = (0 : ZMod 2); simp
    map_add' := fun t u => by change (∑ x, f x * (t x + u x)) = _; simp [mul_add, Finset.sum_add_distrib]; rfl }
  map_zero' := AddMonoidHom.ext fun t => by change (∑ x, 0 * t x) = (0 : ZMod 2); simp
  map_add' f t := AddMonoidHom.ext fun u => by
    change (∑ x, (f x + t x) * u x) = _
    simp [add_mul, Finset.sum_add_distrib]
    rfl

theorem permutationDot_equivariant [Fintype X] [MulAction G X] (g : G) (f t : Functions X) :
    permutationDot X (g • f) (g • t) = g • permutationDot X f t :=
  Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x => f x * t x)

variable [AddCommGroup V] [Module (ZMod 2) V] [IsAddKleinFour V]
  [Fintype (NonzeroPoints V)]

open scoped Classical in
private theorem signBit_weilTwo (x y : V) :
    signBit (weilTwo V x y) = if x=0 ∨ y=0 ∨ x=y then 0 else 1 :=
  weilTwo_apply _ _

open scoped Classical in
private theorem dotTerm (x y : NonzeroPoints V) (b c : ZMod 2) :
    b*c + signBit (weilTwo V (b • x.val) (c • y.val)) = if y=x then b*c else 0 := by
  classical
  have cases (u : ZMod 2) : u=0 ∨ u=1 := (by decide : ∀ w : ZMod 2, w=0 ∨ w=1) u
  rcases cases b with rfl | rfl <;> rcases cases c with rfl | rfl <;>
    simp only [zero_mul, mul_zero, one_mul, zero_smul, one_smul, signBit_weilTwo,
      true_or, or_true, ite_true, add_zero, zero_add, ite_self]
  by_cases h : x = y
  · subst y; simp
  · have vne : x.val ≠ y.val := fun he => h (Subtype.ext he)
    simp [x.property,y.property,vne,Ne.symm h,show (1:ZMod 2)+1=0 by decide]

theorem permutationDot_orthogonal (three : Nat.card (NonzeroPoints V) = 3)
    (f t : Functions (NonzeroPoints V)) :
    signBit (permutationDot _ f t) = (permutationSplitting V three f).1 * (permutationSplitting V three t).1 +
      signBit (weilTwo V (permutationSplitting V three f).2 (permutationSplitting V three t).2) := by
  classical
  change (∑ x, f x * t x) = (∑ x, f x) * (∑ y, t y) +
    signBit (weilTwo V (∑ x, f x • x.val) (∑ y, t y • y.val))
  have prod : (∑ x, f x) * (∑ y, t y) = ∑ y, ∑ x, f x * t y :=
    (Finset.sum_mul_sum Finset.univ Finset.univ f t).trans Finset.sum_comm
  rw [prod]
  simp only [map_sum,AddMonoidHom.finsetSum_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  simp only [dotTerm,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end
end Fpt.MilneTate
