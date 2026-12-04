import Fpt.References.PolynomialPresentation
import Fpt.References.PastenFractionField

/-! Demeyer's finite-field polynomial-ring DPRM theorem and its computational
presentation. The statement names the indeterminate and a generator of the
constant field. `Fpt.References.DemeyerTheorem` proves both the existential
and the single-equation formulation. -/

namespace Fpt.Demeyer
noncomputable section

/-- The finite-field case of Demeyer's theorem, with explicit Turing
semidecidability for finite tuples in the polynomial presentation. -/
def PolynomialDPRM (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] [Algebra (ZMod p) k] [Primcodable k]
    (a : k), IntermediateField.adjoin (ZMod p) ({a} : Set k) = ⊤ →
    ∀ (n : ℕ) (s : (Fin n → Polynomial k) → Prop),
      (PolynomialCodes.presentation (k := k)).CE s → NamedDef (Fractions.polynomialParams a) s

theorem definable_ce (k : Type) [Field k] [Finite k] [Primcodable k] (a : k)
    {n : ℕ} {s : (Fin n → Polynomial k) → Prop} (h : NamedDef (Fractions.polynomialParams a) s) :
    (PolynomialCodes.presentation (k := k)).CE s := by
  obtain ⟨φ,hφ⟩ := h
  exact ((PolynomialCodes.presentation (k := k)).realize_ce (Fractions.polynomialParams a) φ).of_eq
    (fun x => hφ _)

end
end Fpt.Demeyer
