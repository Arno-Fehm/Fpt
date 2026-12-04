import WeilConjectures.GroupTheory.TateModule
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Rank of the target of an integral theta pairing. -/

namespace Fpt.MilneConstant

open AddCommGroup

noncomputable section

variable (k : Type*) [Field k] [CharP k 3] [IsAlgClosed k] [Fact (Nat.Prime 2)]

/-- The two-adic Tate module of the multiplicative group of the algebraic closure has rank one. -/
theorem tate_fieldUnits_rankOne :
    Nonempty (tateModule 2 (Additive kˣ) ≃ₗ[ℤ_[2]] (Fin 1 → ℤ_[2])) := by
  apply tateModule.nonempty_linearEquiv_of_natCard_eq 2 (Additive kˣ) _ 1
  · change Nat.card (rootsOfUnity 2 k) = 2
    exact (IsPrimitiveRoot.neg_one 3 (by decide)).card_rootsOfUnity
  · intro c
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c.toMul : k) zero_lt_two
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz
      exact Units.ne_zero c.toMul hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    exact hz

end
end Fpt.MilneConstant
