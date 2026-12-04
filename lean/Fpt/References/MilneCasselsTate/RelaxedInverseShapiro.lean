import Fpt.References.MilneCasselsTate.RelaxedRootLocalUnits
import Fpt.References.MilneCasselsTate.RelaxedRootCharacters
import Fpt.References.MilneCasselsTate.RelaxedShapiroInertia

/-! Inverse Shapiro carries root-field units to cocycles unramified
away from the base places supporting those units and the ramification
of the permutation action. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.CompletedPlace Fpt.MilneLocalEuler.Shapiro MulAction
noncomputable section

variable {k X : Type} [Field k] [CharP k 3] [Finite k]
local notation "F" => RatFunc k
local notation "S" => SeparableClosure F
local notation "G" => Gal(SeparableClosure (RatFunc k)/RatFunc k)
variable [MulAction Gal(SeparableClosure (RatFunc k)/RatFunc k) X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul Gal(SeparableClosure (RatFunc k)/RatFunc k) X]
local notation "Ω" => orbitRel.Quotient G X
local notation "H" o => stabilizer G (Quotient.out o)
local notation "L" o => IntermediateField.fixedField (H o)

private local instance : NeZero (2 : S) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩

/-- Inverse Shapiro is inertia-trivial wherever inertia fixes the
permutation set and each root-field support avoids the entire fibre. -/
theorem rootUnit_permutation_cocycle_zero
    (T : (o : Ω) → Finset (AlgebraicCurve.Place k (L o)))
    (u : (o : Ω) → FunctionField.SUnits.units k (L o) (T o))
    (c : cocycles G (Functions X))
    (hc : ∀ o : Ω, orbitEquiv G X (QuotientAddGroup.mk' _ c) o =
      (openSubgroupSquareClassEquiv (H o) (stabilizer_isOpen G o.out)).symm
        (QuotientGroup.mk (u o).val))
    (ν : FinitePlace k) (g : absoluteInertia ν)
    (fixes : ∀ x : X, placeRestriction ν g.val • x = x)
    (outside : ∀ (o : Ω) (w : AlgebraicCurve.Place k (L o)), w ∈ T o →
      w.restrict F ≠ MilneTate.curvePlace k (some ν)) :
    c.val (placeRestriction ν g.val) = 0 := by
  apply permutation_cocycle_zero_of_orbit_characters c _ fixes
  intro o σ
  let τ : H o := ⟨σ⁻¹ * placeRestriction ν g.val * σ, by
    change (σ⁻¹ * placeRestriction ν g.val * σ) • o.out = o.out
    rw [mul_smul, mul_smul, fixes, inv_smul_smul]⟩
  change (orbitEquiv G X (QuotientAddGroup.mk' _ c) o).toMul τ = 1
  rw [hc o]
  let : NeZero ((2 : ℕ) : S) := ⟨by exact_mod_cast (NeZero.ne (2 : S))⟩
  obtain ⟨t, ht⟩ := IsSepClosed.exists_pow_nat_eq ((u o).val.val : S) 2
  apply stabilizer_character_one_of_fixes_root _ _ _ t ht τ
  have : FiniteDimensional F (L o) := finite_fixedField _ (stabilizer_isOpen G o.out)
  have hL (x : L o) : placeRestriction ν g.val (σ x) = σ x := by
    have h := (IntermediateField.mem_fixedField_iff (H o) _).mp x.property τ.val τ.property
    change σ⁻¹ (placeRestriction ν g.val (σ x)) = (x : S) at h
    have e := congrArg (fun y : S => σ y) h
    change σ (σ.symm (placeRestriction ν g.val (σ x))) = σ x at e
    simpa only [AlgEquiv.apply_symm_apply] using e
  have h := inertia_fixes_conjugate_of_supportedUnit ν (L o) (T o) (outside o) (u o) t ht σ g hL
  change σ⁻¹ (placeRestriction ν g.val (σ t)) = t
  rw [h]
  exact σ.symm_apply_apply t

end
end Fpt.MilneCasselsTate
