import Fpt.References.BrauerReciprocity.EmbeddedStages
import Fpt.References.BrauerReciprocity.GeneratorCharacter
import Fpt.References.MilneTate.BrauerLocal.TauNaturality
import Fpt.References.MilneTate.LocalHilbertStageInjection

/-! Restrict a faithful cyclic character to a decomposition group. Its
restricted class vanishes precisely when the parameter is a local norm. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.MilneTate.BrauerLocal Fpt.MilneTate.BrauerStage
noncomputable section
set_option maxHeartbeats 1300000
variable {G H : Type} [CommGroup G] [Group H] [Finite G] [Finite H]

theorem exists_generator_restriction (g : G) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (φ : H →* G) (hf : Function.Injective φ)
    (χ : Additive G →+ AddCircle (1 : ℚ))
    (hχ : χ (.ofMul g) = ((1 / Nat.card G : ℚ) : AddCircle (1 : ℚ))) :
    ∃ h : H, (∀ s, s ∈ Subgroup.zpowers h) ∧
      χ (.ofMul (φ h)) = ((1 / Nat.card H : ℚ) : AddCircle (1 : ℚ)) := by
  let d := φ.range.index
  have size : d * Nat.card H = Nat.card G := by
    rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
    exact φ.range.index_mul_card
  have hd : 0 < d := Nat.pos_of_ne_zero fun eq =>
    Nat.card_pos.ne' (by simpa [eq] using size.symm : Nat.card G = 0)
  obtain ⟨h, hh⟩ := φ.range.pow_index_mem g
  have order : orderOf h = Nat.card H := by
    rw [← orderOf_injective φ hf, hh, orderOf_pow, orderOf_eq_card_of_forall_mem_zpowers hg]
    change Nat.card G / (Nat.card G).gcd d = Nat.card H
    rw [← size, Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hd]
  refine ⟨h, fun s => ?_, ?_⟩
  · have top : Subgroup.zpowers h = ⊤ := (Subgroup.card_eq_iff_eq_top _).mp
      ((Nat.card_zpowers h).trans order)
    rw [top]
    exact Subgroup.mem_top s
  · rw [hh, ofMul_pow, map_nsmul, hχ]
    let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℚ))
    change d • π (1 / (Nat.card G : ℚ)) = π (1 / (Nat.card H : ℚ))
    rw [← map_nsmul]
    apply congrArg π
    rw [nsmul_eq_mul, ← size, Nat.cast_mul]
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hH : (Nat.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp

section Fields
open TauCeti
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (j : SeparableClosure K →ₐ[K] SeparableClosure L) (E : Stage K) [IsCyclic Gal(E/K)] (U : Stage L)
  (inside : E.toIntermediateField.map j ≤ U.toIntermediateField.restrictScalars K)

/-- In the local compositum the restriction of a global cyclic class is zero
exactly when its parameter is a norm from that compositum. -/
theorem restriction_cyclic_eq_zero_iff_norm
    (inj : Function.Injective (stageRestriction j E U inside))
    (g : Gal(E/K)) (hg : ∀ s, s ∈ Subgroup.zpowers g) (a : Kˣ) :
    Brauer.restrictionWith j (inflation E (cyclicClassAdd E g hg (.ofMul a))) = 0 ↔
      ∃ x : U, Algebra.norm L x = algebraMap K L (a : K) := by
  let φ := stageRestriction j E U inside
  letI : CommGroup Gal(E/K) := IsCyclic.commGroup
  letI : IsCyclic Gal(U/L) := isCyclic_of_injective φ inj
  let n := Nat.card Gal(E/K)
  letI : NeZero n := ⟨Nat.card_pos.ne'⟩
  let χ := generatorCharacter g hg n rfl
  have hgχ := generatorCharacter_apply g hg n rfl
  obtain ⟨h, hh, hhχ⟩ := exists_generator_restriction g hg φ inj χ hgχ
  let χU := χ.comp φ.toAdditive
  let χE := χ.comp (AlgEquiv.restrictNormalHom (K₁ := SeparableClosure K) E.toIntermediateField).toAdditive
  have he : χE.comp (absoluteGaloisGroupMap j).toMonoidHom.toAdditive =
      χU.comp (AlgEquiv.restrictNormalHom (K₁ := SeparableClosure L) U.toIntermediateField).toAdditive := by
    ext γ
    apply congrArg (fun t : Gal(E/K) => χ (.ofMul t))
    exact (stageRestriction_res j E U inside γ _ (absoluteGaloisGroupMap_commutes j γ)).symm
  have congrClass {α β : Additive (AbsoluteGaloisGroup L) →+ AddCircle (1 : ℚ)}
      (eq : α = β) (ha hb) (b : Lˣ) : characterClass L α ha b = characterClass L β hb b := by
    subst β
    rfl
  let b := Units.map (algebraMap K L).toMonoidHom a
  have resEq : Brauer.restrictionWith j (inflation E (cyclicClassAdd E g hg (.ofMul a))) =
      inflation U (cyclicClassAdd U h hh (.ofMul b)) := by
    rw [inflation_cyclicClassAdd_eq_characterClass E g hg χ (by rwa [← IsGalois.card_aut_eq_finrank K E]),
      characterClass_restrictionWith,
      inflation_cyclicClassAdd_eq_characterClass U h hh χU (by rwa [← IsGalois.card_aut_eq_finrank L U])]
    exact congrClass he _ _ b
  rw [resEq, (inflation_injective U).eq_iff' (map_zero _), cyclicClassAdd_apply,
    ClassFieldTower.Cohomology.finiteCyclicBaseUnitH2Class_eq_zero_iff_norm]
  rfl

end Fields

end
end Fpt.BrauerReciprocity
