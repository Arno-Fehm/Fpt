import Fpt.Section03.General.Kummer
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Basic

/-! The Kummer maps on continuous one-cocycles of a Galois module. The
points fixed by the group are exactly the kernel of the coboundary. -/
namespace Fpt.Kummer
noncomputable section

variable (Γ A : Type*) [Group Γ] [TopologicalSpace Γ] [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DistribMulAction Γ A] [ContinuousSMul Γ A]

/-- Continuous crossed homomorphisms, written additively. -/
def cocycles : AddSubgroup (Γ → A) where
  carrier := {c | Continuous c ∧ ∀ g h : Γ, c (g*h) = c g + g • c h}
  zero_mem' := ⟨continuous_const,by simp⟩
  add_mem' := by
    rintro x y ⟨hxc,hx⟩ ⟨hyc,hy⟩
    refine ⟨hxc.add hyc,fun g h => ?_⟩
    change x (g*h) + y (g*h) = (x g+y g) + g • (x h+y h)
    rw [hx,hy,smul_add]
    abel
  neg_mem' := by
    rintro x ⟨hc,hx⟩
    refine ⟨hc.neg,fun g h => ?_⟩
    change -x (g*h) = -x g + g • -x h
    rw [hx,smul_neg,neg_add]

/-- The one-coboundary of a geometric point a is σ ↦ σa-a. -/
def coboundary : A →+ cocycles Γ A where
  toFun a := ⟨fun g => g • a-a,(continuous_id.smul continuous_const).sub continuous_const,by
    intro g h
    change (g*h) • a-a = (g • a-a)+g • (h • a-a)
    rw [mul_smul,smul_sub]
    abel⟩
  map_zero' := Subtype.ext <| funext (fun _ => by simp)
  map_add' x y := Subtype.ext <| funext (fun g => by change g • (x+y) - (x+y) = _; rw [smul_add]; change _ = (g • x-x) + (g • y-y); abel)

@[simp] theorem fixed_iff (a : A) : a ∈ (coboundary Γ A).ker ↔ ∀ g : Γ, g • a = a := by
  change ((coboundary Γ A) a = 0) ↔ _
  rw [Subtype.ext_iff,funext_iff]
  simp [coboundary,sub_eq_zero]

/-- H¹ with continuous cocycles modulo continuous coboundaries. -/
abbrev continuousHOne := HOne (coboundary Γ A)

end
end Fpt.Kummer
