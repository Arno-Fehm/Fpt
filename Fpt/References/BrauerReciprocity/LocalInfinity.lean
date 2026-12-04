import Fpt.References.MilneLocalEuler.LocalFieldsInfinity
import Fpt.References.BrauerReciprocity.LocalResidueBit

/-! Constants give the canonical identification of the residue field at infinity. -/
namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneLocalEuler IsLocalRing
noncomputable section

def infinityResidueEquiv (k : Type) [Field k] :
    k ≃+* ResidueField (integers (FieldAt (none : Place k))) :=
  RingEquiv.ofBijective ((residue _).comp (infinityConstantInteger k))
    ⟨RingHom.injective _,infinityConstantResidue_surjective⟩

@[simp] theorem infinityResidueEquiv_apply {k : Type} [Field k] (c : k) :
    infinityResidueEquiv k c = residue _ (infinityConstantInteger k c) := rfl

@[simp] theorem infinityConstantInteger_val {k : Type} [Field k] (c : k) :
    (infinityConstantInteger k c : FieldAt (none : Place k)) =
      inclusion (none : Place k) (RatFunc.C c) := rfl

/-- A finite-field isomorphism preserves the bit used in a local symbol. -/
theorem residueBit_map_equiv {F L : Type*} [Field F] [Field L] [Finite F] [Finite L]
    (e : F ≃+* L) (u : Fˣ) : residueBit L (Units.map e.toMonoidHom u) = residueBit F u := by
  apply (by decide : ∀ a b : Multiplicative (ZMod 2), (a=1 ↔ b=1) → a=b)
  rw [residueBit_eq_one_iff,residueBit_eq_one_iff]
  change IsSquare (e (u:F)) ↔ IsSquare (u:F)
  constructor
  · rintro ⟨x,h⟩
    exact ⟨e.symm x,by simpa only [e.symm_apply_apply,map_mul] using congrArg e.symm h⟩
  · rintro ⟨x,h⟩
    exact ⟨e x,by rw [h,map_mul]⟩

end
end Fpt.BrauerReciprocity
