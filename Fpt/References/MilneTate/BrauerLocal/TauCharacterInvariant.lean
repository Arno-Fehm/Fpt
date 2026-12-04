import Fpt.References.MilneTate.BrauerLocal.TauCharacter
import Fpt.References.MilneTate.BrauerLocal.TauCarry
import Fpt.References.BrauerReciprocity.GeneratorCharacter

/-! The local invariant of any unramified character carry. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.MilneTate.BrauerStage TauCeti TauCeti.ClassFieldTheory
noncomputable section

private theorem character_multiple {G : Type} [Group G] {g : G}
    (hg : ∀ s : G, s ∈ Subgroup.zpowers g) {n : ℕ} [NeZero n] (hn : Nat.card G = n)
    (χ χ₀ : Additive G →+ AddCircle (1 : ℚ))
    (h₀ : χ₀ (.ofMul g) = ((1 / n : ℚ) : AddCircle (1 : ℚ))) :
    ∃ m : ℤ, χ = m • χ₀ := by
  have ht : χ (.ofMul g) ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n := by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, ← ofMul_pow, ← hn,
      ← orderOf_eq_card_of_forall_mem_zpowers hg, pow_orderOf_eq_one, ofMul_one, map_zero]
  obtain ⟨m, hm⟩ := AddCircle.exists_zsmul_eq_of_mem_torsionBy (p := (1 : ℚ))
    (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℚ) ≠ 0) ht
  refine ⟨m, ?_⟩
  apply AddMonoidHom.ext
  intro t
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg t.toMul)
  have et : t = i • Additive.ofMul g := congrArg Additive.ofMul hi.symm
  rw [et, map_zsmul, map_zsmul, AddMonoidHom.smul_apply, h₀, hm]

theorem invariant_characterClass_unramified {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E : Stage K) [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E] [IsUnramified K E]
    (χ : Additive Gal(E/K) →+ AddCircle (1 : ℚ)) (a : Kˣ) :
    invariant K (characterClass K
      (χ.comp (AlgEquiv.restrictNormalHom (K₁ := SeparableClosure K) E.toIntermediateField).toAdditive)
      (E.toIntermediateField.isOpen_ker_comp_restrictNormalHom χ) a) =
      (normalizedValuation K a).toAdd • χ (.ofMul (frobeniusAlgEquiv (K := K) (L := E))) := by
  let g := frobeniusAlgEquiv (K := K) (L := E)
  have hg (s : Gal(E/K)) : s ∈ Subgroup.zpowers g := by
    rw [show Subgroup.zpowers g = ⊤ from zpowers_frobeniusAlgEquiv]
    exact Subgroup.mem_top _
  let n := Module.finrank K E
  haveI : NeZero n := ⟨Module.finrank_pos.ne'⟩
  have hn : Nat.card Gal(E/K) = n := IsGalois.card_aut_eq_finrank K E
  let χ₀ := Fpt.BrauerReciprocity.generatorCharacter g hg n hn
  have h₀ : χ₀ (.ofMul g) = ((1 / n : ℚ) : AddCircle (1 : ℚ)) :=
    Fpt.BrauerReciprocity.generatorCharacter_apply g hg n hn
  let r : Additive (AbsoluteGaloisGroup K) →+ Additive Gal(E/K) :=
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := SeparableClosure K) E.toIntermediateField).toAdditive
  have zeroCase : invariant K (characterClass K (χ₀.comp r)
      (E.toIntermediateField.isOpen_ker_comp_restrictNormalHom χ₀) a) =
      (normalizedValuation K a).toAdd • χ₀ (.ofMul g) := by
    rw [← inflation_cyclicClassAdd_eq_characterClass E g hg χ₀ h₀, invariant_frobeniusCarry, h₀,
      ← AddCircle.coe_zsmul]
    congr 1
    simp [zsmul_eq_mul, div_eq_mul_inv, n]
  obtain ⟨m, he⟩ := character_multiple hg hn χ χ₀ h₀
  subst χ
  simp only [AddMonoidHom.smul_comp, AddMonoidHom.smul_apply]
  rw [characterClass_zsmul K _ (E.toIntermediateField.isOpen_ker_comp_restrictNormalHom χ₀),
    map_zsmul, zeroCase, smul_comm m]

end
end Fpt.MilneTate.BrauerLocal
