import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.AddCircle

/-! The character of a finite cyclic group sending a chosen generator
to the reciprocal of the group order in ℚ/ℤ. -/
namespace Fpt.BrauerReciprocity
noncomputable section
variable {G : Type} [Group G] (g : G) (hg : ∀ s, s ∈ Subgroup.zpowers g)
  (n : ℕ) [NeZero n] (hn : Nat.card G = n)

def generatorCharacter : Additive G →+ AddCircle (1 : ℚ) :=
  (ZMod.toRatAddCircle n).comp
    (MulEquiv.toAdditiveLeft (zmodMulEquivOfGenerator hg hn).symm).toAddMonoidHom

omit [NeZero n] in
theorem generatorCharacter_apply :
    generatorCharacter g hg n hn (.ofMul g) = ((1 / n : ℚ) : AddCircle (1 : ℚ)) := by
  change ZMod.toRatAddCircle n ((zmodMulEquivOfGenerator hg hn).symm g).toAdd = _
  rw [zmodMulEquivOfGenerator_symm_apply_generator]
  simpa using ZMod.toRatAddCircle_natCast n 1

theorem zsmul_character_pow (χ : Additive G →+ AddCircle (1 : ℚ)) (i : ℤ) (d : ℕ) :
    i • χ (.ofMul (g ^ d)) = (i * (d : ℤ)) • χ (.ofMul g) := by
  rw [ofMul_pow,map_nsmul,mul_smul,natCast_zsmul]

end
end Fpt.BrauerReciprocity
