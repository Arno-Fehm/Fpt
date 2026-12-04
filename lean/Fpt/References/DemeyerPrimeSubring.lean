import Fpt.References.DemeyerTheorem

/-! Demeyer's Lemma 15, specialized to the prime coefficient field. The
existential formula names the indeterminate T and works in every κ[T]
of the given positive characteristic. -/

namespace Fpt.Demeyer
noncomputable section

private def primeSubringFormula (N : BinaryFormula) (E : EFormula (Fin 3)) : BinaryFormula :=
  let c : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inr 0)
  let f : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inl 0)
  let T : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inl 1)
  ((N.call ![c,T]).conj (E.call ![c,f,T])).quantify

/-- A single existential formula defines the polynomials with prime-field
coefficients inside κ[T], where T is the only named element. -/
theorem prime_subring (p : ℕ) [Fact p.Prime] :
    ∃ δ : BinaryFormula, ∀ (k : Type) [Field k] [Finite k] [CharP k p] (x : Polynomial k),
      δ.Holds x Polynomial.X ↔ ∃ f : Polynomial (ZMod p), x = f.map (ZMod.castHom (dvd_refl p) k) := by
  have hTrue : REPred (fun _ : Fin 1 → ℕ => True) :=
    ComputablePred.to_re ⟨fun _ => isTrue trivial,Computable.const true⟩
  obtain ⟨N,hN⟩ := DemeyerNative.numerical p _ hTrue
  obtain ⟨E,hE⟩ := DemeyerNative.prime_evaluation p
  refine ⟨primeSubringFormula N E,?_⟩
  intro k _ _ _ x
  have monomial (c : Polynomial k) : BinaryFormula.Holds N c Polynomial.X ↔ ∃ n : ℕ, c=Polynomial.X^n := by
    let v : Fin 1 → Polynomial k := fun _ => c
    have he : Fin.snoc v Polynomial.X = ![c,Polynomial.X] := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        fin_cases j
        rfl
    change N.Realize ![c,Polynomial.X] ↔ _
    refine (iff_of_eq (congrArg N.Realize he.symm)).trans ((hN k v).trans ?_)
    exact ⟨fun ⟨a,ha,_⟩ => ⟨a 0,ha 0⟩,fun ⟨n,hn⟩ => ⟨fun _ => n,fun _ => hn,trivial⟩⟩
  change (primeSubringFormula N E).Realize ![x,Polynomial.X] ↔ _
  simp only [primeSubringFormula,EFormula.realize_quantify,EFormula.realize_conj,
    realize_pair,realize_triple,MvPolynomial.eval₂Hom_X',Sum.elim_inr,Sum.elim_inl,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · rintro ⟨w,hc,hw⟩
    obtain ⟨n,hn⟩ := (monomial _).mp hc
    refine ⟨Encoding.decode p n,(hE k _ x).mp ?_⟩
    simpa only [Encoding.code_decode,←hn] using hw
  · rintro ⟨f,hf⟩
    exact ⟨fun _ => Polynomial.X^(Encoding.code f),(monomial _).mpr ⟨Encoding.code f,rfl⟩,(hE k f x).mpr hf⟩

end
end Fpt.Demeyer
