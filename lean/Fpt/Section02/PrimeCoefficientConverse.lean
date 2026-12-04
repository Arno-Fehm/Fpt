import Fpt.References.DemeyerPrimeSubring

/-! The converse for nonconstant parameters at the end of Section 2.7. -/

namespace Fpt
noncomputable section

namespace PrimeCoefficientConverse

/-- Require that each witness for the polynomial-ring formula lies in the
subring defined by φ, with the second free variable as generator. -/
private def restrictedFormula (φ δ : BinaryFormula) : BinaryFormula :=
  let guard (j : Fin δ.witnesses) := φ.call ![MvPolynomial.X (.inr j),MvPolynomial.X (.inl (1 : Fin 2))]
  let matrix : EFormula (Fin 2 ⊕ Fin δ.witnesses) := ⟨0,δ.matrix.rename Sum.inl⟩
  ((Arithmetic.allFin _ guard).conj matrix).quantify

private theorem restrictedFormula_iff {R : Type} [CommRing R] (φ δ : BinaryFormula) (v : Fin 2 → R) :
    (restrictedFormula φ δ).Realize v ↔ Fractions.restricted φ δ (v 1) v := by
  rw [restrictedFormula,EFormula.realize_quantify]
  apply exists_congr
  intro w
  simp only [EFormula.realize_conj,Arithmetic.realize_allFin,realize_pair,MvPolynomial.eval₂Hom_X',
    Sum.elim_inr,Sum.elim_inl]
  apply and_congr_right
  intro _
  simp [EFormula.Realize,Function.comp_def]

end PrimeCoefficientConverse

/-- From a uniform existential definition of κ[u], one recovers a uniform
existential definition of the prime-coefficient subring for every
nonconstant parameter u. -/
theorem primeCoefficientConverse {p : ℕ} [Fact p.Prime] {φ : BinaryFormula} (hφ : DefinesPolyRing p φ) :
    ∃ ψ : BinaryFormula, ∀ (k : Type) [Field k] [Finite k] [CharP k p] (x u : RatFunc k),
      ¬IsConstant u → (ψ.Holds x u ↔ InPrimePolyRing p x u) := by
  obtain ⟨δ,hδ⟩ := Demeyer.prime_subring p
  refine ⟨φ.conj (PrimeCoefficientConverse.restrictedFormula φ δ),?_⟩
  intro k _ _ _ x u hu
  let ι := (Polynomial.aeval u : Polynomial k →ₐ[k] RatFunc k).toRingHom
  have hi : Function.Injective ι := transcendental_iff_injective.mp (transcendental_of_nonconstant hu)
  have restrict (g : Polynomial k) : Fractions.restricted φ δ u ![ι g,u] ↔ δ.Holds g Polynomial.X := by
    have hv : ι ∘ ![g,Polynomial.X] = ![ι g,u] := by
      funext j
      fin_cases j <;> simp [ι]
    rw [←hv]
    exact Fractions.restricted_image φ δ ι hi u _ (fun z => hφ k z u)
  let j := ZMod.castHom (dvd_refl p) k
  have eval (f : Polynomial (ZMod p)) : ι (f.map j) = f.eval₂ (ZMod.castHom (dvd_refl p) _) u := by
    change Polynomial.aeval u (f.map j) = _
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    have e : (algebraMap k (RatFunc k)).comp j = ZMod.castHom (dvd_refl p) (RatFunc k) := Subsingleton.elim _ _
    rw [e]
  change (φ.conj _).Realize ![x,u] ↔ _
  rw [EFormula.realize_conj,PrimeCoefficientConverse.restrictedFormula_iff]
  change φ.Holds x u ∧ Fractions.restricted φ δ u ![x,u] ↔ _
  constructor
  · rintro ⟨hx,hd⟩
    obtain ⟨g,hg⟩ := (hφ k x u).mp hx
    change ι g = x at hg
    obtain ⟨f,hf⟩ := (hδ k g).mp ((restrict g).mp (by rwa [hg]))
    exact ⟨f,(eval f).symm.trans ((congrArg ι hf.symm).trans hg)⟩
  · rintro ⟨f,hf⟩
    have hg : ι (f.map j) = x := (eval f).trans hf
    refine ⟨(hφ k x u).mpr ⟨_,hg⟩,?_⟩
    rw [←hg]
    exact (restrict _).mpr ((hδ k _).mpr ⟨f,rfl⟩)

end
end Fpt
