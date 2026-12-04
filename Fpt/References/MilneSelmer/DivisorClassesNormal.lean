import Fpt.References.MilneSelmer.NormalPlace
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-! Passing a chosen affine prime of a separable function field to a prime in
its finite Galois normal closure. Both fields stay inside the original
separable closure, and the map of their integer rings is induced by inclusion. -/

namespace Fpt.MilneSelmer
open IsDedekindDomain
noncomputable section

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]
section Embedding
variable {L N : Type*} [Field L] [Field N] [Algebra K L] [Algebra K N]
  [Algebra A L] [Algebra A N] [IsScalarTower A K L] [IsScalarTower A K N]

/-- The map of affine rings induced by an embedding of function fields. -/
def affineIntegerMap (e : L →ₐ[K] N) :
    integralClosure A L →ₐ[A] integralClosure A N :=
  (e.restrictScalars A).mapIntegralClosure

@[simp] theorem affineIntegerMap_val (e : L →ₐ[K] N) (x : integralClosure A L) :
    (affineIntegerMap e x : N) = e (x : L) := rfl

variable [FiniteDimensional K L] [FiniteDimensional K N] [Algebra.IsSeparable K L]
  [Algebra.IsSeparable K N]

/-- Every chosen height-one prime of the affine model lifts along a field
embedding, with its contraction recorded as an equality of ideals. -/
theorem exists_prime_above_embedding (e : L →ₐ[K] N)
    (w : HeightOneSpectrum (integralClosure A L)) :
    ∃ W : HeightOneSpectrum (integralClosure A N),
      W.asIdeal.comap (affineIntegerMap (A := A) e).toRingHom = w.asIdeal := by
  let D := integralClosure A L
  let B := integralClosure A N
  let j := affineIntegerMap (A := A) e
  letI : Algebra D B := j.toRingHom.toAlgebra
  letI : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  letI : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A N
  letI : Algebra.IsIntegral D B := Algebra.IsIntegral.tower_top (R := A)
  have hj : Function.Injective (algebraMap D B) :=
    fun _ _ h => Subtype.ext (e.injective (congrArg (fun t : B => (t : N)) h))
  obtain ⟨Q,hQ,hc⟩ := w.asIdeal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := B) (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hj]; exact bot_le)
  have hQn : Q ≠ ⊥ := by
    rintro rfl
    exact w.ne_bot (hc.symm.trans (Ideal.comap_bot_of_injective _ hj))
  exact ⟨⟨Q,hQ,hQn⟩,hc⟩

end Embedding

section Normal
variable {S Γ : Type*} [Field S] [Algebra K S] [IsGalois K S] [LinearOrderedCommGroupWithZero Γ]

/-- Every chosen prime of a finite, possibly nonnormal intermediate field
is a center of a conjugate of the original valuation. -/
theorem finite_place_center (L : IntermediateField K S) [FiniteDimensional K L]
    [Algebra A L] [IsScalarTower A K L]
    (ν : HeightOneSpectrum A) (q : HeightOneSpectrum (integralClosure A L))
    (under : q.asIdeal.under A = ν.asIdeal) (v : Valuation S Γ)
    (integral : ∀ a : A, v (algebraMap K S (algebraMap A K a)) ≤ 1)
    (small : ∀ a : A, v (algebraMap K S (algebraMap A K a)) < 1 ↔ a ∈ ν.asIdeal) :
    ∃ σ : Gal(S/K), Centered q (v.comap (σ.toRingHom.comp L.val.toRingHom)) := by
  let N : FiniteGaloisIntermediateField K S := ⟨IntermediateField.normalClosure K L S⟩
  letI : Algebra A N := ((algebraMap K N).comp (algebraMap A K)).toAlgebra
  letI : IsScalarTower A K N := IsScalarTower.of_algebraMap_eq' rfl
  let e : L →ₐ[K] N := IntermediateField.inclusion (IntermediateField.le_normalClosure L)
  let j := affineIntegerMap (A := A) e
  obtain ⟨W,hW⟩ := exists_prime_above_embedding e q
  have contract : W.asIdeal.under A = ν.asIdeal := by
    rw [← under, Ideal.under_def, Ideal.under_def, ← hW, Ideal.comap_comap]
    exact congrArg (fun f => W.asIdeal.comap f) (RingHom.ext fun a => (j.commutes a).symm)
  obtain ⟨σ,hσ⟩ := normal_place_center N ν W contract v integral small
  refine ⟨σ,⟨fun z => hσ.integral (j z),fun z => ?_⟩⟩
  have hz : j z ∈ W.asIdeal ↔ z ∈ q.asIdeal := by
    change z ∈ W.asIdeal.comap j.toRingHom ↔ _
    rw [hW]
  exact (hσ.small (j z)).trans hz

end Normal
end
end Fpt.MilneSelmer
