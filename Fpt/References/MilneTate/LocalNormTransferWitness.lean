import Fpt.References.MilneTate.LocalNormTransferArithmetic
import Fpt.References.MilneTate.LocalHilbertCup

/-! Arithmetic witnesses for the cohomological transfer on orbit fields of degree at most three. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler
noncomputable section

private theorem squareClass_eq_one_iff_isSquare {K : Type*} [Field K] (a : Kˣ) :
    (QuotientGroup.mk a : squareClasses K) = 1 ↔ IsSquare (a : K) := by
  rw [QuotientGroup.eq_one_iff]
  change (∃ r : Kˣ, r^2 = a) ↔ _
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,by simpa [pow_two] using (congrArg Units.val hr).symm⟩
  · rintro ⟨r,hr⟩
    have h : r ≠ 0 := by
      rintro rfl
      simp at hr
    exact ⟨Units.mk0 r h, Units.ext (by simpa [pow_two] using hr.symm)⟩

/-- A pairing on square classes that separates its second argument detects
some class in the norm image. -/
theorem exists_nonzero_pairing_norm (K L : Type*)
    [Field K] [CharP K 3] [Field L]
    [Algebra K L] [FiniteDimensional K L] (hdeg : Module.finrank K L ≤ 3)
    (hcard : Nat.card (squareClasses K) = 4)
    {D : Type*} [Zero D] (B : squareClasses K → squareClasses K → D)
    (nondegenerate : ∀ b, (∀ a, B a b = 0) → b = 1) :
    ∃ (a : Kˣ) (b : Lˣ), B (QuotientGroup.mk a)
      (QuotientGroup.mk (Units.map (Algebra.norm K) b)) ≠ 0 := by
  classical
  have : Nontrivial (squareClasses K) := not_subsingleton_iff_nontrivial.mp (by
    intro hs
    let := hs
    have := Nat.card_unique (α := squareClasses K)
    omega)
  obtain ⟨s,hs⟩ := exists_ne (1 : squareClasses K)
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective s
  obtain ⟨z,hz⟩ := exists_nonsquare_norm_of_finrank_le_three K L hdeg
    ⟨(u:K), fun h => hs ((squareClass_eq_one_iff_isSquare u).mpr h)⟩
  have hz₀ : z ≠ 0 := by
    rintro rfl
    exact hz (by simp)
  let b := Units.mk0 z hz₀
  have hb : (QuotientGroup.mk (Units.map (Algebra.norm K) b) : squareClasses K) ≠ 1 :=
    fun h => hz ((squareClass_eq_one_iff_isSquare _).mp h)
  by_contra! hall
  apply hb
  apply nondegenerate
  intro a
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective a
  exact hall u b

theorem exists_nonzero_squareClassCup_norm_of_nondegenerate (K L : Type*)
    [Field K] [CharP K 3] [NeZero (2 : SeparableClosure K)] [Field L]
    [Algebra K L] [FiniteDimensional K L] (hdeg : Module.finrank K L ≤ 3)
    (hcard : Nat.card (squareClasses K) = 4)
    (nondegenerate : ∀ b : squareClasses K, (∀ a, squareClassCup K a b = 0) → b = 1) :
    ∃ (a : Kˣ) (b : Lˣ), squareClassCup K (QuotientGroup.mk a)
      (QuotientGroup.mk (Units.map (Algebra.norm K) b)) ≠ 0 :=
  exists_nonzero_pairing_norm K L hdeg hcard (squareClassCup K) nondegenerate

end
end Fpt.MilneTate
