import Mathlib.FieldTheory.IsSepClosed
import TauCeti.FieldTheory.Galois.Restriction

/-! Pull back a Galois cover of function fields to an extension of the
target field. The geometric generic point can be lifted once, and each
element of the absolute Galois group then acts through a deck transformation. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
variable {k L M F Ω : Type*} [Field k] [Field L] [Field M] [Field F] [Field Ω]
  [Algebra k L] [Algebra k M] [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]

theorem exists_galois_lift (a : L →ₐ[k] M) (j : L →ₐ[k] F) [IsSepClosed Ω]
    [IsGalois a.fieldRange M] :
    ∃ b : M →ₐ[k] Ω, (∀ t, b (a t) = algebraMap F Ω (j t)) ∧
      ∀ σ : Gal(Ω/F), ∃ τ : Gal(M/k), τ ∈ a.fieldRange.fixingSubgroup ∧
        ∀ x, b (τ x) = σ (b x) := by
  let A := a.fieldRange
  let i : A →ₐ[k] F := j.comp a.equivFieldRange.symm.toAlgHom
  letI : Algebra A Ω := ((algebraMap F Ω).comp i.toRingHom).toAlgebra
  haveI : IsScalarTower k A Ω := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap k Ω t = algebraMap F Ω (i (algebraMap k A t))
    rw [i.commutes, ← IsScalarTower.algebraMap_apply]
  let lift : M →ₐ[A] Ω := IsSepClosed.lift
  let b := lift.restrictScalars k
  refine ⟨b, fun t => ?_, fun σ => ?_⟩
  · have eq := lift.commutes (a.equivFieldRange t)
    change b (a t) = algebraMap F Ω (j (a.equivFieldRange.symm (a.equivFieldRange t))) at eq
    simpa only [a.equivFieldRange.symm_apply_apply] using eq
  · let c : M →ₐ[A] Ω := ⟨σ.toRingHom.comp lift.toRingHom, fun t =>
      (congrArg σ (lift.commutes t)).trans (σ.commutes (i t))⟩
    obtain ⟨τ, hτ⟩ := lift.exists_comp_eq_of_normal c
    refine ⟨τ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff A _).mpr ?_, fun x =>
      DFunLike.congr_fun hτ x⟩
    intro x hx
    exact τ.commutes (⟨x,hx⟩ : A)

end
end Fpt.MilneConstant.ShaTate
