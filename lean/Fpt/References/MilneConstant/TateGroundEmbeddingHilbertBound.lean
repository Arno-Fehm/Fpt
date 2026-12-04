import Fpt.References.MilneConstant.TateBoundedEmbeddingDescent
import Fpt.References.MilneConstant.TateCompleteLinearSeries

/-! A coordinate bound for the descended embedding in terms of the Hilbert polynomial. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory MonObj Scheme.Modules ProjectiveSpace

universe u

noncomputable section

/-- Higher cohomology vanishing computes the number of coordinates in the complete
linear series from the value of the Hilbert polynomial at the chosen exponent. -/
theorem finrankH_zero_tensorPow_eq_hilbertPolynomial_char_three {k : Type u} [Field k]
    [CharP k 3] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    (P : Polynomial ℚ) (n : ℕ) (hn : 0 < n) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    P.eval (n : ℚ) = (L.tensorPow n).eulerChar k →
      P.eval (n : ℚ) = ((L.tensorPow n).finrankH k 0 : ℚ) := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  intro hP
  have hχ : (L.tensorPow n).eulerChar k = ((L.tensorPow n).finrankH k 0 : ℤ) := by
    rw [eulerChar_eq_sum_range_of_subsingleton k _ (D := 0)
      (subsingleton_H_symmetric_ample_tensorPow_char_three A L hL hsymm n hn)]
    simp
  rw [hP, hχ, Int.cast_natCast]

/-- Over the ground field, a symmetric ample module has a bounded power whose
complete linear series is a closed immersion. The Hilbert polynomial of the original
module bounds the number of homogeneous coordinates by its maximum on the bounded
range of twists. -/
theorem exists_ground_bounded_completeLinearSeries_char_three {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L)) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    let B := 3 * (IsAbelianVariety.dim A + 1)^2
    ∃ P : Polynomial ℚ, P.natDegree = IsAbelianVariety.dim A ∧
      (∀ j : ℕ, P.eval (j : ℚ) = (L.tensorPow j).eulerChar k) ∧
      ∃ (n r : ℕ), 0 < n ∧ n ≤ B ∧
        P.eval (n : ℚ) = (r : ℚ) ∧
        r ≤ (Finset.range (B + 1)).sup (fun j => ⌈P.eval (j : ℚ)⌉₊) ∧
        ∃ i : A.left ⟶ ℙ(ULift.{u} (Fin r); Spec (.of k)),
          IsClosedImmersion i ∧ i ≫ ℙ(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k) = A.hom ∧
          Nonempty (twistRestrict i 1 ≅ L.tensorPow n) := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let B := 3 * (IsAbelianVariety.dim A + 1)^2
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  obtain ⟨P, hd, _, hP⟩ := exists_polynomial_natDegree_eq_leadingCoeff_pos k hL
  have hpoly (j : ℕ) : P.eval (j : ℚ) = (L.tensorPow j).eulerChar k :=
    (hP j).trans (by rw [eulerChar_congr k (λ_ (L.tensorPow j))])
  obtain ⟨n, hn, hnB, hvery⟩ := exists_bounded_veryAmple_tensorPow_ground_char_three A L hL hsymm
  let r := (L.tensorPow n).finrankH k 0
  have hr : P.eval (n : ℚ) = (r : ℚ) :=
    finrankH_zero_tensorPow_eq_hilbertPolynomial_char_three A L hL hsymm P n hn (hpoly n)
  refine ⟨P, hd, hpoly, n, r, hn, hnB, hr, ?_, ?_⟩
  · have hmem : n ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hnB)
    have hb := Finset.le_sup (f := fun j : ℕ => ⌈P.eval (j : ℚ)⌉₊) hmem
    simpa only [hr, Nat.ceil_natCast] using hb
  · exact exists_completeLinearSeries_isClosedImmersion (L.tensorPow n) hvery

end

end Fpt.MilneConstant

