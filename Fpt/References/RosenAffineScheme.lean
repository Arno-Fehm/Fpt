import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Field

/-! Dimension and geometric integrality of the affine models used in the Frobenius twist. -/

noncomputable section

namespace Fpt.Rosen

private theorem ringKrullDim_eq_one_iff_nonfield {A : Type*} [CommRing A] [IsDomain A] :
    ringKrullDim A = 1 ↔ Ring.KrullDimLE 1 A ∧ ¬ IsField A := by
  constructor
  · intro h
    refine ⟨Ring.krullDimLE_iff.mpr (by simpa using h.le), fun hf => ?_⟩
    rw [ringKrullDim_eq_zero_of_isField hf] at h
    exact zero_ne_one h
  · rintro ⟨h, hf⟩
    apply eq_of_le_of_not_lt ?_ (fun h' => hf ?_)
    · simpa using Ring.krullDimLE_iff.mp h
    · let : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by
        simpa using Order.le_of_lt_succ h')
      exact Ring.KrullDimLE.isField_of_isDomain

/-- An injective integral extension of domains preserves dimension one. -/
theorem ringKrullDim_eq_one_iff_of_integral_injective {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (f : A →+* B) (hf : Function.Injective f) (hi : f.IsIntegral) :
    ringKrullDim A = 1 ↔ ringKrullDim B = 1 := by
  let : Algebra A B := f.toAlgebra
  let : Algebra.IsIntegral A B := ⟨hi⟩
  have hker : RingHom.ker (algebraMap A B) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hf
  have bot_under : (⊥ : Ideal B).under A = ⊥ := by
    simpa only [Ideal.under_def, RingHom.ker_eq_comap_bot] using hker
  have hdim : Ring.KrullDimLE 1 A ↔ Ring.KrullDimLE 1 B := by
    simp only [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    constructor
    · intro h Q hQ hprime
      let : Q.IsPrime := hprime
      have hne : Q.under A ≠ ⊥ := fun hb => hQ (Ideal.eq_bot_of_under_eq_bot hb)
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q
        (h _ hne (Ideal.IsPrime.comap (algebraMap A B)))
    · intro h P hP hprime
      let : P.IsPrime := hprime
      obtain ⟨Q, _, hQ, hcontraction⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B)
        (bot_under.symm ▸ bot_le)
      have hne : Q ≠ ⊥ := fun hb => hP (hcontraction.symm.trans (hb ▸ bot_under))
      let : Q.IsMaximal := h Q hne hQ
      exact hcontraction ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) Q
  rw [ringKrullDim_eq_one_iff_nonfield, ringKrullDim_eq_one_iff_nonfield, hdim,
    Algebra.IsIntegral.isField_iff_isField (R := A) (S := B) hf]

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- The structure map of the affine scheme of a `k`-algebra. -/
abbrev affineStructureMorphism : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

theorem affineStructureMorphism_separated : IsSeparated (affineStructureMorphism k A) :=
  inferInstance

theorem affineStructureMorphism_finiteType [Algebra.FiniteType k A] :
    LocallyOfFiniteType (affineStructureMorphism k A) ∧ QuasiCompact (affineStructureMorphism k A) := by
  refine ⟨HasRingHomProperty.Spec_iff.mpr ?_, inferInstance⟩
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem affineStructureMorphism_dimension (hdim : ringKrullDim A = 1) :
    topologicalKrullDim (Spec (CommRingCat.of A)) = 1 :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := A)).trans hdim

/-- Affine geometric integrality follows by testing the tensor products with field extensions. -/
theorem affineStructureMorphism_geometricallyIntegral
    (h : ∀ (E : Type u) [Field E] [Algebra k E], IsDomain (A ⊗[k] E)) :
    GeometricallyIntegral (affineStructureMorphism k A) := by
  constructor
  rw [geometrically_iff_of_commRing]
  intro E _ _ Z fst snd hp
  let : IsDomain (A ⊗[k] E) := h E
  exact IsIntegral.of_isIso ((pullbackSpecIso k A E).symm ≪≫ hp.isoPullback.symm).hom

end Fpt.Rosen
