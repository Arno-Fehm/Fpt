import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Complexity

namespace FptComparator

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Theorem 1.1 in characteristic three. One existential ring formula defines
`k[u]` inside `k(t)` for every finite field `k` of characteristic three and every `u`. -/
theorem theorem_1_1_char_three :
    ∃ φ : FirstOrder.Language.ring.Formula (Fin 2), φ.IsExistential ∧
      ∀ (k : Type) [field : Field k] [finite : Finite k] [charThree : CharP k 3] (x u : RatFunc k),
        φ.Realize ![x, u] ↔ ∃ f : Polynomial k, Polynomial.aeval u f = x := by
  sorry

end FptComparator
