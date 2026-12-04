import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! A finite list of Hilbert polynomials for the fixed-polynomial regularity bound.
The samples are positive twists, where higher coherent cohomology vanishes. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section

/-- Bounded integral section counts at twists 1 through g+1 suffice.
The leading coefficient and the constant term may also vary in the family. -/
theorem finite_polynomials_of_bounded_samples (g : ℕ) (bound : Fin (g+1) → ℕ) :
    ∃ list : Finset (Polynomial ℚ), ∀ P : Polynomial ℚ, P.natDegree ≤ g →
      (∀ i : Fin (g+1), ∃ n ≤ bound i, P.eval ((i.val : ℚ)+1) = n) → P ∈ list := by
  classical
  let pts (i : Fin (g+1)) : ℚ := (i.val : ℚ)+1
  let S : Set (Polynomial ℚ) := {P | P.natDegree ≤ g ∧
    ∀ i, ∃ n ≤ bound i, P.eval (pts i) = n}
  let code (P : S) (i : Fin (g+1)) : Fin (bound i + 1) :=
    ⟨(P.property.2 i).choose, Nat.lt_succ_of_le (P.property.2 i).choose_spec.1⟩
  have hcode : Function.Injective code := by
    intro P Q e
    apply Subtype.ext
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P.val Q.val (f := pts)
    · intro a b hab
      apply Fin.ext
      exact_mod_cast (add_right_cancel hab : (a.val : ℚ) = (b.val : ℚ))
    · intro i
      exact (P.property.2 i).choose_spec.2.trans
        ((congrArg (fun z : (j : Fin (g+1)) → Fin (bound j+1) => ((z i).val : ℚ)) e).trans
          (Q.property.2 i).choose_spec.2.symm)
    · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (max_le P.property.1 Q.property.1)
  let : Finite S := Finite.of_injective code hcode
  refine ⟨S.toFinite.toFinset,fun P deg vals => ?_⟩
  exact (S.toFinite.mem_toFinset).2 ⟨deg, vals⟩

/-- Any fixed-polynomial bound, such as a regularity bound for ideal sheaves,
can be made uniform on a family with bounded positive integer samples. -/
theorem uniform_bound_of_polynomial_samples (g : ℕ) (bound : Fin (g+1) → ℕ)
    (req : Polynomial ℚ → ℕ) :
    ∃ D : ℕ, ∀ P : Polynomial ℚ, P.natDegree ≤ g →
      (∀ i : Fin (g+1), ∃ n ≤ bound i, P.eval ((i.val : ℚ)+1) = n) → req P ≤ D := by
  classical
  obtain ⟨s,hs⟩ := finite_polynomials_of_bounded_samples g bound
  exact ⟨s.sup req,fun P deg tests => Finset.le_sup (f := req) (hs P deg tests)⟩

end
end Fpt.MilneConstant.TateGraph
