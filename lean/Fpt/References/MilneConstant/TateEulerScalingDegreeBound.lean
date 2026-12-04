import Fpt.References.MilneConstant.TateGroundEmbeddingHilbertBound
import Fpt.References.MilneConstant.TateTorsionEulerCharacteristic

/-! Degree bounds from the coherent Euler-characteristic scaling under doubling. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory MonObj Scheme.Modules ProjectiveSpace

universe u

noncomputable section

private theorem eq_monomial_of_eval_mul_four (P : Polynomial ℚ) (g : ℕ)
    (h : ∀ n : ℕ, 0 < n → P.eval (4 * (n : ℚ)) = 4^g * P.eval (n : ℚ)) :
    P = Polynomial.monomial g (P.coeff g) := by
  have he : P.comp (Polynomial.C 4 * Polynomial.X) = Polynomial.C (4^g) * P := by
    have hs : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℚ)) :=
      Nat.cast_injective.comp Nat.succ_injective
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective hs).mono ?_)
    rintro _ ⟨n : ℕ, rfl⟩
    simpa only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using h (n + 1) (Nat.succ_pos n)
  ext j
  rw [Polynomial.coeff_monomial]
  by_cases hj : g = j
  · simp [hj]
  · have hc := congrArg (fun Q : Polynomial ℚ => Q.coeff j) he
    rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at hc
    have hs : P.coeff j * ((4 : ℚ)^j - 4^g) = 0 := by
      rw [mul_sub, hc, mul_comm, sub_self]
    have hn : (4 : ℚ)^j - 4^g ≠ 0 :=
      sub_ne_zero.mpr (fun h => hj
        (pow_right_injective₀ (by norm_num : (0 : ℚ) < 4) (by norm_num) h).symm)
    simp only [hj, ↓reduceIte]
    exact (mul_eq_zero.mp hs).resolve_right hn

/-- If the Euler characteristic scales by the degree of the doubling isogeny, the
cohomological dimension of every positive power is determined by the Hilbert degree. -/
theorem factorial_mul_finrankH_zero_eq_degree_mul_pow_of_eulerScaling {k : Type u}
    [Field k] [CharP k 3] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    (hscale : ∀ n : ℕ, 0 < n → A.hom.hilbertFunction L (4*n) =
      (4 : ℤ)^(IsAbelianVariety.dim A) * A.hom.hilbertFunction L n)
    (n : ℕ) (hn : 0 < n) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    let g := IsAbelianVariety.dim A
    (g.factorial : ℤ) * ((L.tensorPow n).finrankH k 0 : ℤ) =
      A.hom.degree L * (n : ℤ)^g := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let g := IsAbelianVariety.dim A
  obtain ⟨P, _, hP, hdeg⟩ := A.hom.exists_polynomial_degree_eq_factorial_mul_coeff L hL
  change (A.hom.degree L : ℚ) = (g.factorial : ℚ) * P.coeff g at hdeg
  have he : P = Polynomial.monomial g (P.coeff g) := by
    apply eq_monomial_of_eval_mul_four
    intro m hm
    change P.eval (4 * (m : ℚ)) = 4^IsAbelianVariety.dim A * P.eval (m : ℚ)
    rw [← Nat.cast_ofNat (R := ℚ) (n := 4), ← Nat.cast_mul, hP, hP, hscale m hm]
    push_cast
    norm_num
  have hχ : (L.tensorPow n).eulerChar k = ((L.tensorPow n).finrankH k 0 : ℤ) := by
    rw [eulerChar_eq_sum_range_of_subsingleton k _ (D := 0)
      (subsingleton_H_symmetric_ample_tensorPow_char_three A L hL hsymm n hn)]
    simp
  have hP' : P.eval (n : ℚ) = ((L.tensorPow n).finrankH k 0 : ℚ) := by
    rw [hP]
    change ((L.tensorPow n).eulerChar k : ℚ) = _
    rw [hχ, Int.cast_natCast]
  have hev : P.eval (n : ℚ) = P.coeff g * (n : ℚ)^g := by
    calc
      P.eval (n : ℚ) = (Polynomial.monomial g (P.coeff g)).eval (n : ℚ) :=
        congrArg (Polynomial.eval (n : ℚ)) he
      _ = _ := by simp
  change (g.factorial : ℤ) * ((L.tensorPow n).finrankH k 0 : ℤ) =
    A.hom.degree L * (n : ℤ)^g
  have hQ : (g.factorial : ℚ) * ((L.tensorPow n).finrankH k 0 : ℚ) =
      (A.hom.degree L : ℚ) * (n : ℚ)^g := by
    rw [← hP', hdeg, hev, _root_.mul_assoc]
  exact_mod_cast hQ

/-- A degree-only bound on the homogeneous coordinate count, given the coherent
Euler-characteristic scaling under doubling. -/
theorem exists_ground_degree_bounded_completeLinearSeries_of_eulerScaling {k : Type u}
    [Field k] [CharP k 3] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    (hscale : ∀ n : ℕ, 0 < n → A.hom.hilbertFunction L (4*n) =
      (4 : ℤ)^(IsAbelianVariety.dim A) * A.hom.hilbertFunction L n)
    (D : ℕ) (hD : A.hom.degree L ≤ D) :
    let g := IsAbelianVariety.dim A
    let B := 3 * (g + 1)^2
    ∃ (n r : ℕ), 0 < n ∧ n ≤ B ∧ r ≤ D * B^g ∧
      ∃ i : A.left ⟶ ℙ(ULift.{u} (Fin r); Spec (.of k)),
        IsClosedImmersion i ∧ i ≫ ℙ(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k) = A.hom ∧
        Nonempty (twistRestrict i 1 ≅ L.tensorPow n) := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  let g := IsAbelianVariety.dim A
  let B := 3 * (g + 1)^2
  obtain ⟨n, hn, hnB, hvery⟩ := exists_bounded_veryAmple_tensorPow_ground_char_three A L hL hsymm
  let r := (L.tensorPow n).finrankH k 0
  have he : (g.factorial : ℤ) * (r : ℤ) = A.hom.degree L * (n : ℤ)^g :=
    factorial_mul_finrankH_zero_eq_degree_mul_pow_of_eulerScaling A L hL hsymm hscale n hn
  have hr : r ≤ D * B^g := by
    have hb : (r : ℤ) ≤ (D : ℤ) * (B : ℤ)^g := by
      calc
        (r : ℤ) = 1 * r := by ring
        _ ≤ (g.factorial : ℤ) * r := by gcongr; exact_mod_cast Nat.factorial_pos g
        _ = _ := he
        _ ≤ (D : ℤ) * (B : ℤ)^g := by gcongr
    exact_mod_cast hb
  exact ⟨n, r, hn, hnB, hr, exists_completeLinearSeries_isClosedImmersion (L.tensorPow n) hvery⟩

end

end Fpt.MilneConstant

