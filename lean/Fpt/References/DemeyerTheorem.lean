import Fpt.References.DemeyerArithmetic
import Fpt.References.DemeyerEvaluation
import Fpt.References.DemeyerSingleEquation
import Fpt.References.DemeyerTransfer

/-! The finite-field polynomial-ring DPRM theorem cited in §1.1. These
proofs take place in the polynomial ring with the indeterminate named. -/
namespace Fpt
open Polynomial

theorem DemeyerNative.prime_evaluation (p : ℕ) [Fact p.Prime] :
    ∃ E : EFormula (Fin 3), ∀ (k : Type) [Field k] [Finite k] [CharP k p]
      (f : Polynomial (ZMod p)) (x : Polynomial k), E.Realize ![X^(Encoding.code f),x,X] ↔
        x = f.map (ZMod.castHom (dvd_refl p) k) := by
  obtain ⟨U,hU⟩ := DemeyerNative.pow_one_add p
  obtain ⟨B,hB⟩ := DemeyerNative.degree_bound p
  exact DemeyerNative.prime_evaluation_of_interfaces (DemeyerNative.numerical p) hU hB

/-- Over every finite field of characteristic p, all c.e. polynomial-tuple
relations have existential definitions with T and a field generator named. -/
theorem Demeyer.polynomialDPRM (p : ℕ) [Fact p.Prime] : Demeyer.PolynomialDPRM p := by
  obtain ⟨E,hE⟩ := DemeyerNative.prime_evaluation p
  exact DemeyerNative.dprm_of_native_evaluation (DemeyerNative.numerical p) hE

/-- Demeyer's equivalence with a single polynomial equation over the named
polynomial ring, for tuples in any computable presentation. -/
theorem Demeyer.singleEquationDPRM (p : ℕ) [Fact p.Prime] : Demeyer.SingleEquationDPRM p :=
  Demeyer.singleEquation_of_polynomialDPRM (Demeyer.polynomialDPRM p)

end Fpt
