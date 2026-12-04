import Fpt.Section01.Notation
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Definability

/-! The parameter in the introductory example. The substitution T ↦ 1/T is an
automorphism of k(T) and moves k[T]. This applies to arbitrary fields k. -/
namespace Fpt
open FirstOrder
open Polynomial

variable (k : Type) [Field k]

theorem inv_X_not_polynomial : ¬ InPolyRing (RatFunc.X : RatFunc k)⁻¹ RatFunc.X := by
  intro h
  obtain ⟨f,hf⟩ := (polyRing_X _).mp h
  have he : f * Polynomial.X = 1 := by
    apply RatFunc.algebraMap_injective k
    rw [map_mul, RatFunc.algebraMap_X, hf, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one]
  have h0 := congrArg (Polynomial.eval (0 : k)) he
  simp at h0

/-- Inversion of the parameter, fixing the constants. -/
theorem exists_parameter_inversion :
    ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, σ RatFunc.X = RatFunc.X⁻¹ := by
  let u : RatFunc k := RatFunc.X⁻¹
  have hu : Transcendental k u := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨a,ha⟩
    have he : (RatFunc.X : RatFunc k) = RatFunc.C a⁻¹ := by
      simpa [u] using congrArg (fun x : RatFunc k => x⁻¹) ha
    apply Polynomial.X_ne_C a⁻¹
    exact RatFunc.algebraMap_injective k he
  let E := IntermediateField.adjoin k {u}
  have hE : E = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    have hm : u ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    simpa [u] using E.inv_mem hm
  let e := RatFunc.algEquivOfTranscendental u hu
  exact ⟨e.trans ((IntermediateField.equivOfEq hE).trans IntermediateField.topEquiv),
    RatFunc.algEquivOfTranscendental_X u hu⟩

/-- Even allowing arbitrary first-order quantifiers, no parameter-free formula
in the language of rings defines k[T] inside k(T). -/
theorem polynomial_ring_not_parameter_free_definable :
    letI := FirstOrder.Ring.compatibleRingOfRing (RatFunc k)
    ¬ (∅ : Set (RatFunc k)).Definable₁ Language.ring {x | InPolyRing x RatFunc.X} := by
  let := FirstOrder.Ring.compatibleRingOfRing (RatFunc k)
  obtain ⟨σ,hσ⟩ := exists_parameter_inversion k
  let e := FirstOrder.Ring.languageEquivEquivRingEquiv.symm σ.toRingEquiv
  intro h
  obtain ⟨φ,hφ⟩ := Set.empty_definable_iff.mp h
  have iffFormula (v : Fin 1 → RatFunc k) : InPolyRing (v 0) RatFunc.X ↔ φ.Realize v :=
    Set.ext_iff.mp hφ v
  let v : Fin 1 → RatFunc k := fun _ => RatFunc.X
  have hX : InPolyRing (v 0) RatFunc.X := ⟨Polynomial.X, aeval_X _⟩
  have hImage := (iffFormula (e ∘ v)).mpr
    ((Language.StrongHomClass.realize_formula e φ).mpr ((iffFormula v).mp hX))
  change InPolyRing (σ RatFunc.X) RatFunc.X at hImage
  rw [hσ] at hImage
  exact inv_X_not_polynomial k hImage

end Fpt
