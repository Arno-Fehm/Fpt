import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic

/-! The two-valued quadratic character of the multiplicative group of a finite field. -/
namespace Fpt.BrauerReciprocity
noncomputable section

def residueBit (F : Type*) [Field F] [Finite F] : Fˣ →* Multiplicative (ZMod 2) := by
  classical
  let := Fintype.ofFinite F
  let χ := quadraticChar F
  refine {
    toFun := fun u => if χ (u:F) = 1 then 1 else Multiplicative.ofAdd 1
    map_one' := by simp [χ]
    map_mul' := ?_ }
  intro u w
  rw [Units.val_mul,map_mul]
  rcases quadraticChar_dichotomy u.ne_zero with hu | hu <;>
    rcases quadraticChar_dichotomy w.ne_zero with hw | hw <;>
      simp [χ,hu,hw,show Multiplicative.ofAdd (1:ZMod 2)*Multiplicative.ofAdd 1=1 by decide]

theorem residueBit_eq_one_iff {F : Type*} [Field F] [Finite F] (u : Fˣ) :
    residueBit F u = 1 ↔ IsSquare (u:F) := by
  classical
  let := Fintype.ofFinite F
  change (if quadraticChar F (u:F) = 1 then (1 : Multiplicative (ZMod 2)) else Multiplicative.ofAdd 1) = 1 ↔ _
  by_cases h : IsSquare (u:F)
  · rw [if_pos ((quadraticChar_one_iff_isSquare u.ne_zero).mpr h)]
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [if_neg (fun e => h ((quadraticChar_one_iff_isSquare u.ne_zero).mp e))]
    exact ⟨fun e => False.elim ((by decide : Multiplicative.ofAdd (1:ZMod 2) ≠ 1) e),
      fun s => False.elim (h s)⟩

theorem residueBit_toAdd_eq_zero_iff {F : Type*} [Field F] [Finite F] (u : Fˣ) :
    (residueBit F u).toAdd = 0 ↔ IsSquare (u:F) := residueBit_eq_one_iff u

end
end Fpt.BrauerReciprocity
