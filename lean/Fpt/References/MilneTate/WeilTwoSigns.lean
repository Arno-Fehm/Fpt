import Fpt.References.MilneTate.WeilTwo
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! Identification of the two additive sign coordinates with the actual
second roots of unity of a field in characteristic different from two. -/

namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Multiplicative
noncomputable section

variable (F : Type*) [Field F]

def signToRoots : SignGroup →* rootsOfUnity 2 F :=
  (signUnit F).codRestrict _ (fun s => (mem_rootsOfUnity' 2 _).mpr (signUnit_sq F s))

private theorem cases_sign (s : SignGroup) : s = 1 ∨ s = ofAdd 1 :=
  (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s.toAdd

theorem signToRoots_bijective [NeZero (2:F)] : Function.Bijective (signToRoots F) := by
  have minus : (1:F) ≠ -1 := fun h => (NeZero.ne (2:F)) (by linear_combination h)
  have other : ofAdd (1 : ZMod 2) ≠ 1 := by decide
  constructor
  · intro s t h
    have eq := congrArg (fun u : rootsOfUnity 2 F => (u.val:F)) h
    change (signUnit F s : F) = (signUnit F t : F) at eq
    rcases cases_sign s with rfl | rfl <;> rcases cases_sign t with rfl | rfl <;>
      first | rfl | exfalso; simpa [signUnit, other, minus, Ne.symm minus] using eq
  · intro u
    have sq := (mem_rootsOfUnity' 2 u.val).mp u.property
    rcases sq_eq_one_iff.mp sq with h | h
    · refine ⟨1, Subtype.ext (Units.ext ?_)⟩
      simpa [signToRoots] using h.symm
    · refine ⟨ofAdd 1, Subtype.ext (Units.ext ?_)⟩
      simpa [signToRoots, signUnit, other] using h.symm

/-- In additive notation, one bit is the sign −1 and zero is the sign +1. -/
def muTwoRootsEquiv [NeZero (2:F)] : MuTwo ≃+ Additive (rootsOfUnity 2 F) :=
  (MulEquiv.ofBijective (signToRoots F) (signToRoots_bijective F)).toAdditive

theorem muTwoRootsEquiv_val [NeZero (2:F)] (s : MuTwo) :
    (muTwoRootsEquiv F s).toMul.val = (muTwoSign F s).toMul := rfl

end
end Fpt.MilneTate
