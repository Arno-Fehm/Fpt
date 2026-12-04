import Fpt.Section02.CoefficientFormula
import Fpt.Section02.RecoveringCoefficients
import Fpt.Section02.EncodingEvaluation

/-! The final formulas for hᵢ(Y^(p+1)+1/g_Q(T)) in the proof of Theorem 1.1. -/
namespace Fpt
open Polynomial
noncomputable section
namespace PoleReductionProof

variable {p Q : ℕ} [Fact p.Prime]

private abbrev Bi (p : ℕ) := Polynomial (Polynomial (ZMod p))
private def base (p Q : ℕ) : Bi p := C ((X : Polynomial (ZMod p))^Q-X)
private def numer (p Q : ℕ) : Bi p := X^(p+1)*base p Q+1
private def divisor (p Q : ℕ) : Bi p := (numer p Q)^Q*base p Q-numer p Q*(base p Q)^Q

/-- Keeping the factor g_Q(T) in both cleared denominators enforces
definedness of the inner and outer substitutions. -/
def expressions (p Q : ℕ) : Fin 2 → RationalExpression p :=
  ![⟨(base p Q)^(Q+1),divisor p Q⟩,⟨numer p Q*(base p Q)^Q,divisor p Q⟩]

private theorem eval_base {K : Type*} [Field K] [CharP K p] (u y : K) :
    RationalExpression.valuePoly (base p Q) u y = g Q u := by
  simp [RationalExpression.valuePoly,base,g,primeEval,eval₂_pow]

private theorem eval_numer {K : Type*} [Field K] [CharP K p] (u y : K) :
    RationalExpression.valuePoly (numer p Q) u y = y^(p+1)*g Q u+1 := by
  simp [RationalExpression.valuePoly,numer,base,g,primeEval,eval₂_mul,eval₂_pow]

private theorem eval_divisor {K : Type*} [Field K] [CharP K p] (u y : K) :
    RationalExpression.valuePoly (divisor p Q) u y =
      (y^(p+1)*g Q u+1)^Q*g Q u-(y^(p+1)*g Q u+1)*(g Q u)^Q := by
  simp [RationalExpression.valuePoly,divisor,numer,base,g,primeEval,eval₂_mul,eval₂_pow]

private theorem cleared_divisor {K : Type*} [Field K] [CharP K p] (u y : K) (hu : g Q u ≠ 0) :
    RationalExpression.valuePoly (divisor p Q) u y = g Q (y^(p+1)+asH0 Q u)*(g Q u)^(Q+1) := by
  let w := y^(p+1)+asH0 Q u
  have he : y^(p+1)*g Q u+1 = w*g Q u := by
    simp [w,asH0,add_mul,hu]
  rw [eval_divisor,he]
  change (w*g Q u)^Q*g Q u-w*g Q u*(g Q u)^Q = (w^Q-w)*(g Q u)^(Q+1)
  rw [mul_pow,pow_succ]
  ring

theorem expressions_defined {K : Type*} [Field K] [CharP K p] (hQ : 0 < Q) (i : Fin 2) (u y : K) :
    (expressions p Q i).Defined u y ↔ g Q u ≠ 0 ∧ g Q (y^(p+1)+asH0 Q u) ≠ 0 := by
  have he : (expressions p Q i).denom = divisor p Q := by fin_cases i <;> rfl
  rw [RationalExpression.Defined,he]
  by_cases hu : g Q u=0
  · simp [eval_divisor,hu,zero_pow hQ.ne']
  · rw [cleared_divisor u y hu]
    simp [hu]

theorem expressions_values {K : Type*} [Field K] [CharP K p] {u y : K}
    (hu : g Q u ≠ 0) (hw : g Q (y^(p+1)+asH0 Q u) ≠ 0) :
    (expressions p Q 0).value u y = asH0 Q (y^(p+1)+asH0 Q u) ∧
    (expressions p Q 1).value u y = asH1 Q (y^(p+1)+asH0 Q u) := by
  let w := y^(p+1)+asH0 Q u
  have he : y^(p+1)*g Q u+1 = w*g Q u := by simp [w,asH0,add_mul,hu]
  have hvp (A B : Bi p) : RationalExpression.valuePoly (A*B) u y =
      RationalExpression.valuePoly A u y * RationalExpression.valuePoly B u y := eval₂_mul ..
  have hvq (A : Bi p) (n : ℕ) : RationalExpression.valuePoly (A^n) u y =
      RationalExpression.valuePoly A u y ^n := eval₂_pow ..
  change RationalExpression.valuePoly ((base p Q)^(Q+1)) u y / RationalExpression.valuePoly (divisor p Q) u y =
    (1/g Q w) ∧ RationalExpression.valuePoly (numer p Q*(base p Q)^Q) u y /
      RationalExpression.valuePoly (divisor p Q) u y = w/g Q w
  rw [hvq,hvp,hvq,eval_base,eval_numer,he,cleared_divisor u y hu]
  change (g Q u)^(Q+1)/(g Q w*(g Q u)^(Q+1))=1/g Q w ∧
    w*g Q u*(g Q u)^Q/(g Q w*(g Q u)^(Q+1))=w/g Q w
  have hw' : g Q w ≠ 0 := hw
  constructor <;> field_simp [hu,hw',pow_succ]
  ring

def recoveryClassesFormula (Ψ : EFormula (CoefficientFormula.Free 2)) : EFormula (Fin 3) :=
  Ψ.call (Sum.elim ![MvPolynomial.X 0] ![MvPolynomial.X 1,MvPolynomial.X 2])

theorem recoveryClassesFormula_realize {K : Type} [Field K] {Ψ : EFormula (CoefficientFormula.Free 2)}
    (u z₀ z₁ : K) :
    (recoveryClassesFormula Ψ).Realize ![u,z₀,z₁] ↔ Ψ.Realize (Sum.elim ![u] ![z₀,z₁]) := by
  rw [recoveryClassesFormula,EFormula.realize_call]
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | inl i =>
    fin_cases i
    simp
  | inr i => fin_cases i <;> simp

theorem toRecoveryClasses {k : Type} [Field k] [CharP k p] {Ψ : EFormula (CoefficientFormula.Free 2)}
    (hQ : 0 < Q) (h : CoefficientFormula.DefinesClasses (expressions p Q) Ψ k) :
    RecoveryClasses p Q (recoveryClassesFormula Ψ) k where
  nonconstant u z₀ z₁ hu := by
    rw [recoveryClassesFormula_realize,h.nonconstant _ _ hu]
    constructor
    · rintro ⟨f,hf⟩
      have hd := (expressions_defined hQ 0 _ _).mp (hf 0).1
      obtain ⟨h₀,h₁⟩ := expressions_values hd.1 hd.2
      exact ⟨f,hd.1,hd.2,by simpa [h₀] using (hf 0).2,by simpa [h₁] using (hf 1).2⟩
    · rintro ⟨f,hd,hw,h₀,h₁⟩
      obtain ⟨he₀,he₁⟩ := expressions_values hd hw
      refine ⟨f,fun i => ⟨(expressions_defined hQ i _ _).mpr ⟨hd,hw⟩,?_⟩⟩
      fin_cases i
      · simpa [he₀] using h₀
      · simpa [he₁] using h₁
  constant u z₀ z₁ hu hw := h.constant u ![z₀,z₁] hu ((recoveryClassesFormula_realize ..).mp hw) 0

/-- Substituting the evaluation predicate of Section 2.6 into the coefficient
formulas yields the uniform polynomial-ring definition. -/
theorem fromEvaluation {ℓ : ℕ} {Φ : BinaryFormula} {F E : EFormula (Fin 3)}
    (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25 ≤ Q)
    (hF : IsDirectedFrob p F) (hE : CoefficientFormula.EvaluatesCodes p Q E) :
    PolynomialRingTheorem p := by
  obtain ⟨Ψ,hΨ⟩ := CoefficientFormula.exists_definesClasses (expressions p Q) hΦ hQp hQ hF hE
  refine ⟨recoveryFormula p Q (constantsFormula p F) (recoveryClassesFormula Ψ),?_⟩
  intro k _ _ _ x u
  exact recovery_correct hQp hQ (definesConstants_of_directed hF k)
    (toRecoveryClasses (by omega) (hΨ k)) x u

theorem evaluation_correct {ℓ : ℕ} {Φ : BinaryFormula} {F : EFormula (Fin 3)}
    (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q) (hF : IsDirectedFrob p F) :
    CoefficientFormula.EvaluatesCodes p Q (Encoding.evaluation p ℓ Q Φ F) where
  sound _ _ _ _ _ _ _ hu mark _ _ h := Encoding.evaluation_sound hΦ hQp hQ hF hu mark h
  complete _ _ _ _ _ hu f := Encoding.evaluation_complete hΦ hQp hQ hF hu f
  constant _ _ _ _ _ _ _ hu h := Encoding.evaluation_constant hΦ hQp hQ hF hu h

/-- Lemma 2.29 for every finite family of rational expressions, with the
constant and nonconstant parameter clauses both realized by the same formula. -/
theorem coefficientClasses {ℓ n : ℕ} {Φ : BinaryFormula} (r : Fin n → RationalExpression p)
    (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q) :
    ∃ Ψ : EFormula (CoefficientFormula.Free n), ∀ (k : Type) [Field k] [Finite k] [CharP k p],
      CoefficientFormula.DefinesClasses r Ψ k := by
  have hF := directedFormula_correct hΦ hQp hQ
  exact CoefficientFormula.exists_definesClasses r hΦ hQp hQ hF (evaluation_correct hΦ hQp hQ hF)

end PoleReductionProof

/-- The reduction of Theorem 1.1 established by Sections 2.1–2.7. The pole
predicate is the only input. Its defining formula is uniform in the finite
constant field, as is the polynomial-ring formula constructed here. -/
theorem poleReduction (p : ℕ) [hp : Fact p.Prime] : PoleReduction p := by
  intro ℓ Φ hΦ
  let Q := p^25
  have hQp : IsPower p Q := ⟨25,rfl⟩
  have hQ : 25≤Q := (Nat.lt_pow_self hp.out.one_lt).le
  have hF := directedFormula_correct hΦ hQp hQ
  exact PoleReductionProof.fromEvaluation hΦ hQp hQ hF
    (PoleReductionProof.evaluation_correct hΦ hQp hQ hF)

end
end Fpt
