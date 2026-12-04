import Fpt.References.MilneConstant.TateFiniteEmbeddingPolynomials
import Fpt.References.MilneConstant.TateGroundDegreeCoordinateBound

/-! A finite list of Hilbert polynomials for the fixed-polynomial approach
to the finite-field model count. -/
namespace Fpt.MilneConstant
open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj Scheme.Modules
noncomputable section
universe u

theorem finite_hilbertPolynomials_of_degree_bound_char_three (g D : ℕ) :
    ∃ polys : Finset (Polynomial ℚ), ∀ {k : Type u} [Field k] [CharP k 3]
      (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
      (L : A.left.Modules) (_ : IsVeryAmple A.hom L) (_ : Nonempty (overPullback ι[A] L ≅ L)),
      letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
      IsAbelianVariety.dim A = g → A.hom.degree L ≤ D →
      ∃ P ∈ polys, ∀ j : ℕ, P.eval (j : ℚ) = (L.tensorPow j).eulerChar k := by
  let bound (i : Fin (g+1)) := ((i.val+1)^g*D+1)^(g+1)
  obtain ⟨s,hs⟩ := finite_hilbertPolynomials_char_three.{u} g bound
  refine ⟨s,?_⟩
  intro k _ _ A _ _ L hvery hsymm
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  intro hd hD
  have : L.IsInvertible := hvery.isInvertible
  have hL : IsAmple A.hom L := ⟨inferInstance,1,by decide,hvery.of_iso (ρ_ L).symm⟩
  apply hs A L hL hsymm hd
  intro i
  have hdim : topologicalKrullDim A.left = g := by
    rw [← hd]
    exact IsAbelianVariety.topologicalKrullDim_eq A
  have dimNat : ((topologicalKrullDim A.left).unbotD 0).toNat = g := hd
  have pos := (A.hom.degree_pos_of_isAmple_of_nonempty L hL).le
  have h := finrankH_le_degree_pow_of_isVeryAmple_ground A.hom _ (hvery.tensorPow i.val.succ_pos) g hdim
  rw [A.hom.degree_tensorPow L hL,dimNat,← Nat.cast_pow,Int.toNat_mul (Int.natCast_nonneg _) pos,
    Int.toNat_natCast] at h
  exact h.trans (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega : (A.hom.degree L).toNat ≤ D))) _)

end
end Fpt.MilneConstant
