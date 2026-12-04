import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.Equiv.Basic

/-! A uniquely divisible abelian group is a vector space over the rationals. -/

open scoped nonZeroDivisors

namespace Fpt.BrauerReciprocity

/-- Localize the identity of the underlying abelian group at the nonzero
integers to recover its canonical rational vector-space structure. -/
@[instance_reducible] noncomputable def rationalModuleOfDivisibility {V : Type*} [AddCommGroup V]
    (divides : ∀ n : ℕ, 0 < n → Function.Bijective (fun v : V ↦ n • v)) : Module ℚ V := by
  letI : IsLocalizedModule ℤ⁰ (LinearMap.id : V →ₗ[ℤ] V) := {
    map_units := fun s ↦ by
      apply (Module.End.isUnit_iff _).mpr
      have hs : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
      change Function.Bijective (fun v : V ↦ (s : ℤ) • v)
      cases e : (s : ℤ) with
      | ofNat n =>
        have hn : n ≠ 0 := by intro h; simp [h, hs] at e
        simpa using divides n hn.bot_lt
      | negSucc n =>
        have h := (Equiv.neg V).bijective.comp (divides (n + 1) (Nat.succ_pos n))
        change Function.Bijective (fun v : V ↦ (-(↑(n + 1) : ℤ)) • v)
        simp only [neg_zsmul, natCast_zsmul]
        exact h
    surj := fun v ↦ ⟨(v, 1), by simp⟩
    exists_of_eq := fun h ↦ ⟨1, by simpa using h⟩ }
  exact IsLocalizedModule.module ℤ⁰ (A := ℚ) (LinearMap.id : V →ₗ[ℤ] V)

end Fpt.BrauerReciprocity
