import Fpt.References.BrauerReciprocity.LocalResidueBit
import Mathlib.FieldTheory.Finite.GaloisField

/-! A finite-field norm preserves the quadratic character. This
identifies square classes of residue symbols with the values of the
ground-field character on their norms. -/

namespace Fpt.BrauerReciprocity
noncomputable section
variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Finite k] [Finite L]

private theorem exists_negative (K : Type*) [Field K] [Finite K] (odd : ringChar K ≠ 2) :
    ∃ a : Kˣ, residueBit K a ≠ 1 := by
  let := Fintype.ofFinite K
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare odd
  have nz : a≠0 := fun h => ha (h ▸ IsSquare.zero)
  exact ⟨Units.mk0 a nz, fun e => ha ((residueBit_eq_one_iff _).mp e)⟩

private theorem nontrivial_generator {A : Type*} [Group A] (g : A)
    (gen : ∀ a : A, a ∈ Subgroup.zpowers g) (f : A →* Multiplicative (ZMod 2))
    (h : ∃ a, f a ≠ 1) : f g = Multiplicative.ofAdd 1 := by
  have neq : f g ≠ 1 := by
    rintro e
    obtain ⟨a,ha⟩ := h
    obtain ⟨n,rfl⟩ := gen a
    exact ha (by rw [map_zpow,e,one_zpow])
  exact (by decide : ∀ x : Multiplicative (ZMod 2), x≠1 → x=Multiplicative.ofAdd 1) _ neq

theorem residueBit_norm (odd : ringChar k≠2) (u : Lˣ) :
    residueBit k (Units.map (Algebra.norm k) u) = residueBit L u := by
  let : CharP L (ringChar k) := charP_of_injective_ringHom (algebraMap k L).injective _
  have oddL : ringChar L ≠ 2 := by rwa [ringChar.eq L (ringChar k)]
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α:=Lˣ)
  let N := Units.map (Algebra.norm k (S:=L))
  have left : ∃ x, ((residueBit k).comp N) x ≠ 1 := by
    obtain ⟨a,ha⟩ := exists_negative k odd
    obtain ⟨x,hx⟩ := FiniteField.unitsMap_norm_surjective k L a
    exact ⟨x, fun e => ha ((congrArg (residueBit k) hx).symm.trans e)⟩
  have h := (nontrivial_generator g gen ((residueBit k).comp N) left).trans
    (nontrivial_generator g gen (residueBit L) (exists_negative L oddL)).symm
  obtain ⟨n,rfl⟩ := gen u
  exact (((residueBit k).comp N).map_zpow g n).trans
    ((congrArg (· ^ n) h).trans ((residueBit L).map_zpow g n).symm)

end
end Fpt.BrauerReciprocity
