import Fpt.Language
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Computability.Halting
import Mathlib.Data.Fin.Tuple.Basic

/-! Numerical inputs for the finite-field polynomial-ring DPRM theorem.
The last free variable always names the indeterminate. -/
namespace Fpt.DemeyerNative
open Polynomial

def Numerical (p : ℕ) : Prop :=
  ∀ {m : ℕ} (R : (Fin m → ℕ) → Prop), REPred R →
    ∃ H : EFormula (Fin (m+1)), ∀ (k : Type) [Field k] [Finite k] [CharP k p]
      (v : Fin m → Polynomial k), H.Realize (Fin.snoc v X) ↔
        ∃ a : Fin m → ℕ, (∀ i, v i = X^(a i)) ∧ R a

def PowersOfOneAdd (p : ℕ) (U : EFormula (Fin 3)) : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (x z : Polynomial k),
    U.Realize ![x,z,X] ↔ ∃ n : ℕ, z=X^n ∧ x=(1+X)^n

structure DegreeBounds (p : ℕ) (B : EFormula (Fin 3)) : Prop where
  sound : ∀ (k : Type) [Field k] [Finite k] [CharP k p] (x : Polynomial k) (D : ℕ),
    B.Realize ![x,X^D,X] → x.natDegree ≤ D
  complete : ∀ (k : Type) [Field k] [Finite k] [CharP k p] (x : Polynomial k),
    ∃ D : ℕ, B.Realize ![x,X^D,X]

end Fpt.DemeyerNative
