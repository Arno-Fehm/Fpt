import Fpt.References.MilneConstant.AmpleFinitePullback
import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial

/-! The Hilbert polynomial is unchanged by twisting by a torsion invertible module. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory MonObj Scheme.Modules

universe u

noncomputable section

/-- An ample invertible module and its tensor product with a torsion invertible module have
the same Euler characteristic. -/
theorem eulerChar_tensor_torsion_eq {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [Nonempty X]
    (L T : X.Modules) (hL : IsAmple (X ↘ Spec (.of k)) L) [T.IsInvertible]
    (r : ℕ) (hr : 0 < r) (e : T.tensorPow r ≅ 𝟙_ X.Modules) :
    (L ⊗ T).eulerChar k = L.eulerChar k := by
  let M := L ⊗ T
  have : L.IsInvertible := hL.isInvertible
  have : M.IsInvertible := inferInstanceAs (L ⊗ T).IsInvertible
  let er : M.tensorPow r ≅ L.tensorPow r :=
    L.tensorPowTensorObjIso T r ≪≫ (Iso.refl _ ⊗ᵢ e) ≪≫ (ρ_ _)
  have hM : IsAmple (X ↘ Spec (.of k)) M := by
    apply isAmple_of_power M hr
    obtain ⟨_, n, hn, h⟩ := hL.tensorPow hr
    exact ⟨inferInstance, n, hn, h.of_iso (tensorPowerIso er.symm n)⟩
  obtain ⟨P, _, _, hP⟩ := exists_polynomial_natDegree_eq_leadingCoeff_pos k hL
  obtain ⟨Q, _, _, hQ⟩ := exists_polynomial_natDegree_eq_leadingCoeff_pos k hM
  have hstep (n : ℕ) : M.tensorPow (r * n) ≅ L.tensorPow (r * n) :=
    M.tensorPowMulIso r n ≪≫ tensorPowerIso er n ≪≫ (L.tensorPowMulIso r n).symm
  have hpq : Q.comp (Polynomial.C (r : ℚ) * Polynomial.X) =
      P.comp (Polynomial.C (r : ℚ) * Polynomial.X) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_)
    rintro _ ⟨n : ℕ, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ← Nat.cast_mul]
    rw [hQ, hP, eulerChar_congr k (Iso.refl _ ⊗ᵢ hstep n)]
  have heval := congrArg (Polynomial.eval (1 / (r : ℚ))) hpq
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    one_div, mul_inv_cancel₀ hr'] at heval
  have h₁ (N : X.Modules) : N.tensorPow 1 ≅ N := by
    change N ⊗ 𝟙_ X.Modules ≅ N
    exact ρ_ N
  have he₁ (N : X.Modules) : (𝟙_ X.Modules ⊗ N.tensorPow 1).eulerChar k = N.eulerChar k :=
    eulerChar_congr k ((λ_ _) ≪≫ h₁ N)
  have hQ₁ := hQ 1
  have hP₁ := hP 1
  simp only [Nat.cast_one, he₁] at hQ₁ hP₁
  exact_mod_cast hQ₁.symm.trans (heval.trans hP₁)

end

end Fpt.MilneConstant

