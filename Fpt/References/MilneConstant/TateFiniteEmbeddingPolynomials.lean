import Fpt.References.MilneConstant.FiniteHilbertPolynomialSamples
import Fpt.References.MilneConstant.TateGroundEmbeddingHilbertBound

/-! A finite choice of Hilbert polynomials for the projective boundedness argument. -/
namespace Fpt.MilneConstant
open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj Scheme.Modules
noncomputable section
universe u

/-- Bounds on the sections of the first g+1 powers of the embedding bundle
give one finite set of Hilbert polynomials for all the varieties in the family. -/
theorem finite_hilbertPolynomials_char_three (g : ℕ) (bound : Fin (g+1) → ℕ) :
    ∃ polys : Finset (Polynomial ℚ), ∀ {k : Type u} [Field k] [CharP k 3]
      (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
      (L : A.left.Modules) (_ : IsAmple A.hom L) (_ : Nonempty (overPullback ι[A] L ≅ L)),
      letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
      IsAbelianVariety.dim A = g →
      (∀ i : Fin (g+1), (L.tensorPow (i.val+1)).finrankH k 0 ≤ bound i) →
      ∃ P ∈ polys, ∀ j : ℕ, P.eval (j : ℚ) = (L.tensorPow j).eulerChar k := by
  obtain ⟨s,hs⟩ := TateGraph.finite_polynomials_of_bounded_samples g bound
  refine ⟨s,?_⟩
  intro k _ _ A _ _ L hL hsymm
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  intro dim hbound
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  obtain ⟨P,hd,_,hP⟩ := exists_polynomial_natDegree_eq_leadingCoeff_pos k hL
  have hpoly (j : ℕ) : P.eval (j : ℚ) = (L.tensorPow j).eulerChar k :=
    (hP j).trans (by rw [eulerChar_congr k (λ_ (L.tensorPow j))])
  refine ⟨P, hs P (hd.trans dim).le ?_, hpoly⟩
  intro i
  refine ⟨_, hbound i, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using
    finrankH_zero_tensorPow_eq_hilbertPolynomial_char_three A L hL hsymm P
      (i.val+1) (Nat.succ_pos _) (hpoly _)

end
end Fpt.MilneConstant
