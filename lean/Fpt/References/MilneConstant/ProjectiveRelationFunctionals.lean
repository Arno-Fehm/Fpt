import Fpt.References.MilneConstant.ProjectiveMapComparison

/-! The linear algebra used to compare relations after a field extension. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules ProjectiveSpace
open scoped TensorProduct

universe u

noncomputable section

/-- The linear-algebra step: a relation after extension of scalars is incompatible with a
nonzero functional which annihilates the kernel over the ground field. -/
theorem functional_eq_zero_of_relation {k κ G₁ G₂ n a : Type*} [Field k] [Field κ] [Algebra k κ]
    [AddCommGroup G₁] [Module k G₁] [AddCommGroup G₂] [Module k G₂] [Fintype n] [Fintype a]
    (w : (a → k) →ₗ[k] G₁) (hw : Function.Surjective w) (μ : n → G₁ →ₗ[k] G₂)
    (c : n → κ) (i₀ : n) (hc : c i₀ = 1) (u : a → κ)
    (hker : ∀ v : n → a → k, ∑ j, μ j (w (v j)) = 0 → ∑ j, ∑ l, v j l • (c j * u l) = 0)
    (hrel : ∀ z : κ ⊗[k] G₁, ∃ z' : n → κ ⊗[k] G₁, (μ i₀).baseChange κ z =
      ∑ j, ((μ j).baseChange κ (z' j) - c j • (μ i₀).baseChange κ (z' j))) (l : a) : u l = 0 := by
  classical
  let T : (n → a → k) →ₗ[k] G₂ := ∑ j, μ j ∘ₗ w ∘ₗ LinearMap.proj j
  let υ₀ : (a → k) →ₗ[k] κ := ∑ l, (LinearMap.toSpanSingleton k κ (u l)) ∘ₗ LinearMap.proj l
  let Λ₀ : (n → a → k) →ₗ[k] κ := ∑ j, (LinearMap.mulLeft k (c j)) ∘ₗ υ₀ ∘ₗ LinearMap.proj j
  let υ : κ ⊗[k] (a → k) →ₗ[κ] κ := υ₀.liftBaseChange κ
  let Λ : κ ⊗[k] (n → a → k) →ₗ[κ] κ := Λ₀.liftBaseChange κ
  let ι (j : n) : (a → k) →ₗ[k] (n → a → k) := LinearMap.single k (fun _ => a → k) j
  let ικ (j : n) : κ ⊗[k] (a → k) →ₗ[κ] κ ⊗[k] (n → a → k) := (ι j).baseChange κ
  have hT (j : n) (y : a → k) : T (ι j y) = μ j (w y) := by
    simp only [T, ι, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hΛ₀ (j : n) (y : a → k) : Λ₀ (ι j y) = c j * υ₀ y := by
    simp only [Λ₀, ι, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.mulLeft_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hTκ (j : n) (y : κ ⊗[k] (a → k)) :
      T.baseChange κ (ικ j y) = (μ j).baseChange κ (w.baseChange κ y) := by
    induction y using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul r y => simp only [ικ, LinearMap.baseChange_tmul, hT]
  have hΛ (j : n) (y : κ ⊗[k] (a → k)) : Λ (ικ j y) = c j * υ y := by
    induction y using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq, mul_add]
    | tmul r y =>
      simp only [ικ, Λ, υ, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, hΛ₀,
        smul_eq_mul]
      ring
  have hυ : υ (1 ⊗ₜ Pi.single l 1) = u l := by
    simp only [υ, υ₀, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have hkill (x : κ ⊗[k] (n → a → k)) (hx : T.baseChange κ x = 0) : Λ x = 0 := by
    have hex : Function.Exact (LinearMap.ker T).subtype T := T.exact_subtype_ker_map
    obtain ⟨t, rfl⟩ := (Module.Flat.lTensor_exact κ hex x).mp hx
    clear hx
    induction t using TensorProduct.inductionOn with
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, add_zero]
    | tmul r y =>
      change Λ (r ⊗ₜ y.1) = 0
      have h0 : Λ₀ y.1 = 0 := by
        have hy : T y.1 = 0 := y.2
        simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply] at hy
        have h1 := hker y.1 hy
        rw [← h1]
        simp only [Λ₀, υ₀, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.mulLeft_apply, LinearMap.toSpanSingleton_apply, Finset.mul_sum, mul_smul_comm]
      simp only [Λ, LinearMap.liftBaseChange_tmul, h0, smul_zero]
  have hwκ : Function.Surjective (w.baseChange κ) := by
    exact LinearMap.lTensor_surjective κ hw
  obtain ⟨z', hz'⟩ := hrel (w.baseChange κ (1 ⊗ₜ Pi.single l 1))
  choose y hy using fun j => hwκ (z' j)
  let x := ικ i₀ (1 ⊗ₜ Pi.single l 1) - ∑ j, (ικ j (y j) - c j • ικ i₀ (y j))
  have hx : T.baseChange κ x = 0 := by
    simp only [x, map_sub, map_sum, _root_.map_smul, hTκ, hy]
    rw [hz', sub_self]
  have h := hkill x hx
  simp only [x, map_sub, map_sum, _root_.map_smul, hΛ, hυ, hc, one_mul, smul_eq_mul, sub_self,
    Finset.sum_const_zero, sub_zero] at h
  exact h

end

end Fpt.MilneConstant
