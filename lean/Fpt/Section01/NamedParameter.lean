import Fpt.Section01.Consequences
import Fpt.References.SingleEquation

/-! Single-equation formulation of Corollary 1.5 using the named parameter t. -/
namespace Fpt
open MvPolynomial
noncomputable section

theorem variable_not_square (k : Type*) [Field k] (s : RatFunc k) : s ^ 2 ≠ RatFunc.X := by
  intro he
  have hs : s ≠ 0 := by
    intro h
    exact RatFunc.X_ne_zero (by simpa [h] using he.symm)
  have hd := congrArg RatFunc.intDegree he
  rw [pow_two, RatFunc.intDegree_mul hs hs, RatFunc.intDegree_X] at hd
  omega

/-- The quadratic form A² − tB², also in characteristic two. -/
def quadraticNorm : SingleEquation.Norm (Fin 2) :=
  X (.inl 0) ^ 2 - X (.inr 1) * X (.inl 1) ^ 2

theorem quadraticNorm_anisotropic {k : Type} [Field k] (x : RatFunc k) :
    SingleEquation.Anisotropic quadraticNorm ![x,RatFunc.X] := by
  intro a b
  simp [quadraticNorm]
  constructor
  · intro h
    by_cases hb : b = 0
    · simp_all
    · exfalso
      apply variable_not_square k (a / b)
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
      exact sub_eq_zero.mp h
  · rintro ⟨rfl,rfl⟩
    simp

/-- One polynomial equation over the integers, with the named t substituted
for its second free variable, defines L[t] for every algebraic L/F_p. -/
theorem polynomial_diophantine {p : ℕ} [Fact p.Prime] {φ : BinaryFormula}
    (hmain : DefinesPolyRing p φ) :
    ∃ e : DDF.Equation (Fin 2), ∀ (L : Type) [Field L] [CharP L p]
      [Algebra (ZMod p) L] [Algebra.IsAlgebraic (ZMod p) L] (x : RatFunc L),
      e.Holds ![x,RatFunc.X] ↔ ∃ f : Polynomial L, algebraMap (Polynomial L) (RatFunc L) f = x := by
  refine ⟨SingleEquation.compress quadraticNorm φ, ?_⟩
  intro L _ _ _ _ x
  rw [SingleEquation.compress_iff _ _ _ (quadraticNorm_anisotropic x)]
  exact (algebraic_constants hmain L x RatFunc.X).trans (polyRing_X x)

end
end Fpt
