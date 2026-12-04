import Fpt.Section01.ArbitraryUndecidability
import Fpt.References.PPVNamedFrobenius

/-! Corollaries 1.2 and 1.6 combine the independent PPV
polynomial-ring interpretation with the uniform polynomial-ring definition. -/

namespace Fpt
noncomputable section
open MvPolynomial Nat.Partrec Encodable

theorem nonconstant_X (k : Type) [Field k] : ¬ IsConstant (RatFunc.X : RatFunc k) := by
  rintro ⟨a,h⟩
  exact Polynomial.X_ne_C a (by simpa using congrArg RatFunc.num h)

/-- The explicit reduction for Corollary 1.2. The prime-field form of DDF
removes the name of the indeterminate from the output polynomial. -/
theorem halting_reduces_pure_polynomial {p : ℕ} [Fact p.Prime] {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [Fintype k] [CharP k p] :
    (fun c : Code => (c.eval 0).Dom) ≤₀ PolynomialInputs.Solvable (RatFunc k) (p := p) := by
  obtain ⟨B,hB⟩ := PPV.PolynomialRing.exists_polynomialFrobenius p
  obtain ⟨H,hH⟩ := ArbitraryUndecidability.uniform_parameter h B hB
  let q := Fintype.card k
  let A := (EFormula.neAtom ((X 0 : Term (Fin 2))^q) (X 0)).conj H
  let N : SingleEquation.Norm (Fin 2) := DDF.pairEq q (X (.inl 0)) (X (.inl 1))
  have hN (v : Fin 2 → RatFunc k) : SingleEquation.Anisotropic N v := by
    intro a b
    simpa [N,q,DDF.pairEq] using DDF.pairEq_zero_iff a b
  let e := SingleEquation.compress N A
  obtain ⟨l,hl⟩ := PolynomialInputs.represent e.poly
  refine ⟨fun c => PolynomialInputs.specialize p l (encode c),
    ((PolynomialInputs.specialize_prim p l).comp Primrec.encode).to_comp,?_⟩
  intro c
  rw [PolynomialInputs.specialize_iff p e l hl]
  have he (u : RatFunc k) : e.Holds ![u,u^encode c] ↔ ¬IsConstant u ∧ (c.eval 0).Dom := by
    change (SingleEquation.compress N A).Holds ![u,u^encode c] ↔ _
    rw [SingleEquation.compress_iff N A _ (hN _)]
    simp only [A,EFormula.realize_conj,EFormula.realize_neAtom,map_pow,eval₂Hom_X',Matrix.cons_val_zero]
    rw [ne_eq,DDF.pow_card_eq_iff_constant]
    exact and_congr_right fun hu => hH k u hu c
  simp only [he]
  exact ⟨fun hc => ⟨RatFunc.X,nonconstant_X k,hc⟩,fun ⟨_,_,hc⟩ => hc⟩

/-- Corollary 1.2, both forms, with polynomial inputs given in the sparse
prime-field coefficient encoding. -/
theorem undecidability_finite_constants {p : ℕ} [Fact p.Prime] {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [Finite k] [CharP k p] :
    ¬ComputablePred (PolynomialInputs.Solvable (RatFunc k) (p := p)) ∧
      ¬ComputablePred (PolynomialInputs.Truth (RatFunc k) (p := p)) := by
  let := Fintype.ofFinite k
  have hd : ¬ComputablePred (PolynomialInputs.Solvable (RatFunc k) (p := p)) := fun hc =>
    ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible (halting_reduces_pure_polynomial h k) hc)
  exact ⟨hd,fun hc => hd (ComputablePred.computable_of_manyOneReducible (PolynomialInputs.reduces_truth _ _) hc)⟩

/-- Corollary 1.6. The input is the encoded syntax of an existential ring
sentence with the indeterminate t named and prime-field coefficients. -/
theorem undecidability_arbitrary_constants {p : ℕ} [Fact p.Prime] {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [CharP k p] :
    ¬ComputablePred (PolynomialInputs.TruthAt (RatFunc.X : RatFunc k) (p := p)) := by
  let : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
  obtain ⟨B,hB⟩ := PPV.PolynomialRing.exists_polynomialFrobenius p
  exact ArbitraryUndecidability.named_theory_undecidable h B hB k

end
end Fpt
