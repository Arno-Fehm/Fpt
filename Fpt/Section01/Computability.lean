import Fpt.References.Demeyer
import Fpt.References.RationalPresentation
import Fpt.Section01.Relativization

/-! Section 1.1. The DPRM corollaries under the polynomial-ring theorem and
the finite-field input of Demeyer. The meaning of “computably enumerable”
is Mathlib's Turing semidecidability on actual numerator/denominator codes. -/

namespace Fpt
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
  [Algebra (ZMod p) k] [Primcodable k]

theorem named_of_parameter_free {K α I : Type} [CommRing K] (params : I → K)
    {s : (α → K) → Prop} (h : ExDef s) : NamedDef params s := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ.call (fun j => MvPolynomial.X (Sum.inl j)), fun v => ?_⟩
  simpa using (EFormula.realize_call φ (fun j => MvPolynomial.X (Sum.inl j)) (Sum.elim v params)).trans (hφ _)

private theorem fractions_ce {s : (Fin n → RatFunc k) → Prop} (hs : RationalCodes.presentation.CE s) :
    PolynomialCodes.presentation.CE (fun v : Fin (n+n) → Polynomial k => s (Fractions.tuple v)) := by
  classical
  let f (x : Fin (n+n) → PolynomialCodes.Code k) (j : Fin n) : RationalCodes.Code k :=
    (x (j.castAdd n),x (Fin.natAdd n j))
  have hj (j : Fin n) : Primrec (fun x => f x j) :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const (j.castAdd n))).pair
      (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.natAdd n j)))
  have he : Primrec f := Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hj).swap
  have hr : REPred (fun v => s (RationalCodes.val ∘ f v)) :=
    Partrec.comp (show REPred (fun v => s (RationalCodes.val ∘ v)) from hs) he.to_comp
  apply hr.of_eq
  intro x
  apply iff_of_eq
  apply congrArg s
  funext j
  change RationalCodes.val (x (j.castAdd n), x (Fin.natAdd n j)) =
    Fractions.tuple (PolynomialCodes.val ∘ x) j
  simp only [RationalCodes.val, RationalCodes.safe, Fractions.tuple, Function.comp_apply]
  by_cases h : PolynomialCodes.val (x (Fin.natAdd n j)) = 0
  · rw [ite_eq_left h, ite_eq_left h]; simp
  · rw [ite_eq_right h, ite_eq_right h]

/-- Corollary 1.3(a), deduced from Theorem 1.1 and Demeyer's theorem. -/
theorem dprm_with_names {φ : BinaryFormula} (hmain : DefinesPolyRing p φ)
    (hd : Demeyer.PolynomialDPRM p) (a : k)
    (ha : IntermediateField.adjoin (ZMod p) ({a} : Set k) = ⊤)
    (s : (Fin n → RatFunc k) → Prop) :
    NamedDef (ParameterElimination.params a) s ↔ RationalCodes.presentation.CE s := by
  constructor
  · rintro ⟨ψ,hψ⟩
    exact (RationalCodes.presentation.realize_ce (ParameterElimination.params a) ψ).of_eq
      (fun x => hψ _)
  · intro hs
    exact Fractions.transfer hmain a s (hd k a ha _ _ (fractions_ce hs))

/-- Corollary 1.3(b), including both directions of endomorphism preservation. -/
theorem dprm_without_names {φ : BinaryFormula} (hmain : DefinesPolyRing p φ)
    (hd : Demeyer.PolynomialDPRM p) (a : k)
    (ha : IntermediateField.adjoin (ZMod p) ({a} : Set k) = ⊤)
    (s : (Fin n → RatFunc k) → Prop) :
    ExDef s ↔ RationalCodes.presentation.CE s ∧ EndInvariant s := by
  constructor
  · intro hs
    exact ⟨(dprm_with_names hmain hd a ha s).mp (named_of_parameter_free _ hs),
      fun σ _ => endomorphism_preserves hs σ⟩
  · rintro ⟨hc,he⟩
    have hsub : ExDef (fun v : Fin 2 → RatFunc k => v 0 ∈ IntermediateField.adjoin k {v 1}) := by
      refine ⟨fractionFormula φ,fun v => ?_⟩
      have h := defines_generated_field hmain k (v 0) (v 1)
      have hv : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
      change (fractionFormula φ).Realize ![v 0,v 1] ↔ _ at h
      rwa [hv] at h
    exact ParameterElimination.remove_parameters ((dprm_with_names hmain hd a ha s).mpr hc) he hsub

end
end Fpt
