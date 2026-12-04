import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial
import WeilConjectures.AlgebraicGeometry.Modules.PullbackFreeGenerator
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar

/-! Bounded effectivity from coherent cohomology vanishing and the Hilbert polynomial. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme Scheme.Modules

universe u

private theorem exists_pos_eval_ne_zero (P : Polynomial ℚ) (hP : P ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ P.natDegree + 1 ∧ P.eval (n : ℚ) ≠ 0 := by
  classical
  by_contra! h
  let e : ℕ ↪ ℚ := ⟨fun n => ((n + 1 : ℕ) : ℚ),
    fun _ _ he => Nat.add_right_cancel (Nat.cast_injective he)⟩
  let Z := (Finset.range (P.natDegree + 1)).map e
  have hZ : Z.val ⊆ P.roots := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hx)
    exact (Polynomial.mem_roots hP).2 (h (n + 1) (by omega) (by
      simpa only [Finset.mem_range, Nat.succ_le_iff] using hn))
  have := Polynomial.card_le_degree_of_subset_roots hZ
  simp [Z] at this

/-- A nonempty proper scheme has a nonzero Euler characteristic at some positive power of
an ample invertible module, with exponent at most one more than the dimension. -/
theorem exists_pos_tensorPow_eulerChar_ne_zero {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [Nonempty X]
    (L : X.Modules) (hL : IsAmple (X ↘ Spec (.of k)) L) :
    ∃ n : ℕ, 0 < n ∧ n ≤ ((topologicalKrullDim X).unbotD 0).toNat + 1 ∧
      (L.tensorPow n).eulerChar k ≠ 0 := by
  obtain ⟨P, hd, hc, hP⟩ := exists_polynomial_natDegree_eq_leadingCoeff_pos k hL
  have hP₀ : P ≠ 0 := fun h => by simp [h] at hc
  obtain ⟨n, hn, hnd, hnonzero⟩ := exists_pos_eval_ne_zero P hP₀
  refine ⟨n, hn, hd ▸ hnd, ?_⟩
  intro h
  apply hnonzero
  rw [hP, eulerChar_congr k (λ_ (L.tensorPow n)), h, Int.cast_zero]

/-- Vanishing of higher cohomology of positive powers gives a nonzero section in an
exponent bounded by one more than the dimension. -/
theorem exists_pos_tensorPow_section_of_higher_vanishing {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [Nonempty X]
    (L : X.Modules) (hL : IsAmple (X ↘ Spec (.of k)) L)
    (hvan : ∀ n : ℕ, 0 < n → ∀ q : ℕ, 0 < q → Subsingleton ((L.tensorPow n).H q)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ ((topologicalKrullDim X).unbotD 0).toNat + 1 ∧
      ∃ s : 𝟙_ X.Modules ⟶ L.tensorPow n, s ≠ 0 := by
  obtain ⟨n, hn, hd, hχ⟩ := exists_pos_tensorPow_eulerChar_ne_zero L hL
  let M := L.tensorPow n
  have hχ₀ : M.eulerChar k = (M.finrankH k 0 : ℤ) := by
    rw [eulerChar_eq_sum_range_of_subsingleton k M (D := 0) (hvan n hn)]
    simp
  have : Nontrivial (M.H 0) := not_subsingleton_iff_nontrivial.mp fun h => by
    have := h
    apply hχ
    rw [hχ₀, finrankH, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  obtain ⟨x, hx⟩ := exists_ne (0 : M.H 0)
  let y := H.zeroLinearEquiv M x
  refine ⟨n, hn, hd, homOfGlobalSection M y, ?_⟩
  intro he
  apply hx
  apply (H.zeroLinearEquiv M).injective
  rw [map_zero]
  change y = 0
  have h := homOfGlobalSection_app_one M y ⊤
  rw [he] at h
  exact (Scheme.Modules.presheaf_map_id_apply (homOfLE le_top) y).symm.trans
    (h.symm.trans (by rfl))

end Fpt.MilneConstant
