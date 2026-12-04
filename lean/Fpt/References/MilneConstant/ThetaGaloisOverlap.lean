import Mathlib.Algebra.Algebra.Pi
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic

/-! The coordinate maps on the double overlap of a finite Galois field extension. -/

namespace Fpt.MilneConstant

open scoped TensorProduct
open Algebra

variable (k E : Type*) [Field k] [Field E] [Algebra k E]

/-- In the coordinate indexed by `σ`, the overlap map evaluates a pure
tensor `a ⊗ b` as `a * σ b`. -/
noncomputable def galoisOverlapMap : E ⊗[k] E →ₐ[E] ((E ≃ₐ[k] E) → E) :=
  AlgHom.pi fun σ => AlgHom.liftEquiv k E E E σ.toAlgHom

@[simp]
theorem galoisOverlapMap_tmul (a b : E) (σ : E ≃ₐ[k] E) :
    galoisOverlapMap k E (a ⊗ₜ[k] b) σ = a * σ b := by
  simp [galoisOverlapMap, smul_eq_mul]

variable [FiniteDimensional k E] [IsGalois k E]

private theorem galoisOverlapMap_surjective : Function.Surjective (galoisOverlapMap k E) := by
  classical
  let : Fintype (E ≃ₐ[k] E) := Fintype.ofFinite _
  let f := galoisOverlapMap k E
  have separate (σ τ : E ≃ₐ[k] E) (h : τ ≠ σ) :
      ∃ z, f z σ = 1 ∧ f z τ = 0 := by
    obtain ⟨b, hb⟩ : ∃ b, σ b ≠ τ b := by
      by_contra! h'
      exact h (AlgEquiv.ext fun a => (h' a).symm)
    let c := (σ b - τ b)⁻¹
    refine ⟨c ⊗ₜ[k] b - (c * τ b) ⊗ₜ[k] (1 : E), ?_, ?_⟩
    · change galoisOverlapMap k E _ σ = 1
      simp only [map_sub, Pi.sub_apply, galoisOverlapMap_tmul, map_one, mul_one]
      rw [← mul_sub]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hb)
    · change galoisOverlapMap k E _ τ = 0
      simp
  have delta (σ : E ≃ₐ[k] E) :
      ∃ z, ∀ τ, f z τ = if τ = σ then 1 else 0 := by
    choose z hz using separate σ
    let Z (τ : E ≃ₐ[k] E) := if h : τ = σ then 1 else z τ h
    refine ⟨∏ τ, Z τ, fun τ => ?_⟩
    change (f (∏ t, Z t)) τ = _
    rw [map_prod]
    simp only [Finset.prod_apply]
    split_ifs with h
    · subst τ
      apply Finset.prod_eq_one
      intro t _
      by_cases ht : t = σ
      · simp [Z, ht]
      · simpa only [Z, dite_eq_right ht] using (hz t ht).1
    · apply Finset.prod_eq_zero (Finset.mem_univ τ)
      simpa only [Z, dite_eq_right h] using (hz τ h).2
  choose z hz using delta
  intro v
  refine ⟨∑ σ, v σ • z σ, funext fun τ => ?_⟩
  change f (∑ σ, v σ • z σ) τ = v τ
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hz, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Fintype.sum_eq_single τ]
  · simp
  · intro σ h
    simp [Ne.symm h]

/-- The double overlap is the product of copies of the extension field
indexed by its Galois group. The equivalence uses the displayed evaluation
maps, so it specifies the components used for descent. -/
noncomputable def galoisOverlapEquiv : E ⊗[k] E ≃ₐ[E] ((E ≃ₐ[k] E) → E) := by
  classical
  letI : Fintype (E ≃ₐ[k] E) := Fintype.ofFinite _
  let f := galoisOverlapMap k E
  have hdim : Module.finrank E (E ⊗[k] E) = Module.finrank E ((E ≃ₐ[k] E) → E) := by
    rw [Module.finrank_baseChange, Module.finrank_pi_fintype]
    simpa [Nat.card_eq_fintype_card] using (IsGalois.card_aut_eq_finrank k E).symm
  have surj := galoisOverlapMap_surjective k E
  exact AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hdim).mpr surj,
      surj⟩

@[simp]
theorem galoisOverlapEquiv_tmul (a b : E) (σ : E ≃ₐ[k] E) :
    galoisOverlapEquiv k E (a ⊗ₜ[k] b) σ = a * σ b :=
  galoisOverlapMap_tmul k E a b σ

end Fpt.MilneConstant
