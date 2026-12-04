import Fpt.FormulaOperations
import Fpt.Section01.Notation
import Fpt.References.Daans

/-! Explicit existential syntax of the last proposition of §2.7. -/
namespace Fpt
open MvPolynomial
noncomputable section

def recoveryFormula (p Q : ℕ) (C : EFormula (Fin 1)) (Ψ : EFormula (Fin 3)) :
    BinaryFormula :=
  let x : Term (Fin 2 ⊕ Fin 4) := X (.inl 0)
  let u : Term (Fin 2 ⊕ Fin 4) := X (.inl 1)
  let R : Term (Fin 2 ⊕ Fin 4) := X (.inr 0)
  let v : Term (Fin 2 ⊕ Fin 4) := X (.inr 1)
  let z₀ : Term (Fin 2 ⊕ Fin 4) := X (.inr 2)
  let z₁ : Term (Fin 2 ⊕ Fin 4) := X (.inr 3)
  let matrix := (EFormula.atom ((g Q u)*R) 1).conj <|
    (EFormula.atom v (x^(p+1)+R)).conj <|
    (EFormula.atom ((g Q v)*z₀) 1).conj <|
    (EFormula.atom ((g Q v)*z₁) v).conj (Ψ.call ![u,z₀,z₁])
  (C.call ![X 0]).disj matrix.quantify

theorem recoveryFormula_iff (p Q : ℕ) (C : EFormula (Fin 1)) (Ψ : EFormula (Fin 3))
    {K : Type*} [Field K] (x u : K) :
    (recoveryFormula p Q C Ψ).Holds x u ↔ C.Realize ![x] ∨
      (g Q u ≠ 0 ∧ g Q (x^(p+1)+asH0 Q u) ≠ 0 ∧
      Ψ.Realize ![u, asH0 Q (x^(p+1)+asH0 Q u), asH1 Q (x^(p+1)+asH0 Q u)]) := by
  have hx : (fun _ : Fin 1 => x) = ![x] := by funext i; fin_cases i; rfl
  have eval3 {ι : Type} (v : ι → K) (a b c : Term ι) :
      (fun i => eval₂ (Int.castRingHom K) v (![a,b,c] i)) =
      ![eval₂ (Int.castRingHom K) v a, eval₂ (Int.castRingHom K) v b, eval₂ (Int.castRingHom K) v c] := by
    funext i; fin_cases i <;> rfl
  simp [recoveryFormula, BinaryFormula.Holds, g, eval3, hx]
  apply or_congr_right
  constructor
  · rintro ⟨w, hR, hv, h₀, h₁, hΨ⟩
    have hgu : g Q u ≠ 0 := by intro h; change g Q u * w 0 = 1 at hR; simp_all
    have hgv : g Q (w 1) ≠ 0 := by intro h; change g Q (w 1) * w 2 = 1 at h₀; simp_all
    have eR : w 0 = asH0 Q u := by
      apply (eq_div_iff hgu).mpr
      exact (mul_comm _ _).trans hR
    have e₀ : w 2 = asH0 Q (w 1) := by
      apply (eq_div_iff hgv).mpr
      exact (mul_comm _ _).trans h₀
    have e₁ : w 3 = asH1 Q (w 1) := by
      apply (eq_div_iff hgv).mpr
      exact (mul_comm _ _).trans h₁
    rw [eR] at hv
    refine ⟨hgu, hv ▸ hgv, ?_⟩
    rwa [e₀, e₁, hv] at hΨ
  · rintro ⟨hu,hv,hΨ⟩
    let v := x^(p+1)+asH0 Q u
    refine ⟨![asH0 Q u,v,asH0 Q v,asH1 Q v], ?_, rfl, ?_, ?_, hΨ⟩
    · exact mul_one_div_cancel (by exact hu)
    · exact mul_one_div_cancel (by exact hv)
    · change g Q v * (v / g Q v) = v
      rw [mul_comm, div_mul_cancel₀ _ (by exact hv)]

end
end Fpt
