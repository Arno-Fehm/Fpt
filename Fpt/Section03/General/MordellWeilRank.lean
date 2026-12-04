import Fpt.Section03.General.AlternatingObstruction
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-! The rank deduction in Section 3.1. Torsion of odd order in the
Mordell–Weil group is allowed. -/
namespace Fpt.Selmer
noncomputable section
open Fpt.Kummer

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

/-- When the finitely generated group has no rational two-torsion,
the size of its mod-two quotient is two to the rank. -/
theorem card_modTwo_of_no_two_torsion (h : ∀ x : M, (2:ℕ) • x = 0 → x=0) :
    Nat.card (modTwo M) = 2^Module.finrank ℤ M := by
  let T := Submodule.torsion ℤ M
  let π := T.mkQ.toAddMonoidHom
  let f := nsmulAddMonoidHom (α := M) 2
  let f' := nsmulAddMonoidHom (α := M ⧸ T) 2
  have : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have inj : Function.Injective (nsmulAddMonoidHom (α := T) 2) := by
    apply (AddMonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro x hx
    apply Subtype.ext
    exact h x.val (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx))
  have hker : π.ker ≤ f.range := by
    intro x hx
    have hxT : x ∈ T := (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp inj) ⟨x,hxT⟩
    exact ⟨y.val,congrArg Subtype.val hy⟩
  have hπ : Function.Surjective π := T.mkQ_surjective
  have hmap : f.range.map π = f'.range := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨π x,(map_nsmul π 2 x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨a,rfl⟩ := hπ x
      exact ⟨f a,⟨a,rfl⟩,map_nsmul π 2 a⟩
  rw [←finrank_quotient_eq_of_le_torsion (show T ≤ Submodule.torsion ℤ M from le_rfl)]
  change Nat.card (M ⧸ f.range) = _
  rw [←AddSubgroup.index_eq_card,←f.range.index_map_eq hπ hker,hmap]
  exact AddSubgroup.index_range_nsmul (M ⧸ T) 2

/-- In the Selmer-line case, surjectivity of Kummer means the rational
points modulo doubling have order two; their rank must then be one. -/
theorem rank_one_of_modTwo (h : ∀ x : M, (2:ℕ) • x=0 → x=0) (size : Nat.card (modTwo M)=2) :
    Module.finrank ℤ M = 1 := by
  have he : (2:ℕ)^Module.finrank ℤ M = 2^1 := (card_modTwo_of_no_two_torsion h).symm.trans (by simpa using size)
  exact Nat.pow_right_injective (by decide : 1 < 2) he

end
end Fpt.Selmer
