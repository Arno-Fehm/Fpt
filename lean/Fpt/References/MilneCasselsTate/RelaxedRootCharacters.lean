import Fpt.References.MilneLocalEuler.ShapiroSquareClasses

/-! Read the kernel of an open stabilizer character from its square root. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
noncomputable section

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
  [IsSepClosed S] [NeZero (2:S)]

/-- A stabilizer element that fixes a square root belongs to the kernel
of the quadratic character attached to that square class. -/
theorem stabilizer_character_one_of_fixes_root
    (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K)))
    (a : (IntermediateField.fixedField H)ˣ)
    (t : S) (ht : t^2 = algebraMap (IntermediateField.fixedField H) S (a : IntermediateField.fixedField H))
    (g : H) (hg : g.val t = t) :
    ((openSubgroupSquareClassEquiv H ho).symm (QuotientGroup.mk a)).toMul g = 1 := by
  let e := openSubgroupGaloisEquiv H ho
  let q := squareClassCharacterEquiv (K:=IntermediateField.fixedField H) (S:=S)
  have hm : q (QuotientGroup.mk a) = quadraticCharacterMap (S:=S) a := by
    simp only [q, squareClassCharacterEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hn : t ≠ 0 := by
    rintro rfl
    exact ((map_ne_zero (algebraMap (IntermediateField.fixedField H) S)).mpr a.ne_zero)
      (by simpa using ht.symm)
  have h := quadraticCharacterMap_on_root a t ht (e g)
  rw [openSubgroupGaloisEquiv_apply, hg] at h
  have hc : (signUnit S (quadraticCharacterMap (S:=S) a (e g)) : S) = 1 :=
    mul_right_cancel₀ hn (by rw [one_mul]; exact h.symm)
  change q (QuotientGroup.mk a) (e g) = 1
  rw [hm]
  by_contra hn'
  exact NeZero.ne (2 : S) (by
    change ((if quadraticCharacterMap (S:=S) a (e g) = 1 then 1 else -1 : Sˣ) : S) = 1 at hc
    rw [if_neg hn', Units.val_neg, Units.val_one] at hc
    linear_combination -hc)

end
end Fpt.MilneCasselsTate
