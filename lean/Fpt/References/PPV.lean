import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.ModEq

/-! The arithmetic structure of Pasten–Pheidas–Vidaux (2014), §3 and
Thm. 4.3(1). Positive formulas are represented in existential prenex form. -/

namespace Fpt.PPV

def PDiv (p a b : ℕ) : Prop :=
  (∃ j, b = a * p ^ j) ∨ (∃ j, a = b * p ^ j)

theorem pDiv_comm (p a b : ℕ) : PDiv p a b ↔ PDiv p b a := or_comm

inductive AddTerm (α : Type) where
  | var (i : α)
  | zero
  | one
  | add (a b : AddTerm α)
  deriving DecidableEq

def AddTerm.eval {α : Type} (v : α → ℕ) : AddTerm α → ℕ
  | .var i => v i
  | .zero => 0
  | .one => 1
  | .add a b => a.eval v + b.eval v

inductive PositiveMatrix (α : Type) where
  | eqn (a b : AddTerm α)
  | pdiv (a b : AddTerm α)
  | conj (f g : PositiveMatrix α)
  | disj (f g : PositiveMatrix α)

def PositiveMatrix.Realize {α : Type} (p : ℕ) (v : α → ℕ) : PositiveMatrix α → Prop
  | .eqn a b => a.eval v = b.eval v
  | .pdiv a b => PDiv p (a.eval v) (b.eval v)
  | .conj f g => f.Realize p v ∧ g.Realize p v
  | .disj f g => f.Realize p v ∨ g.Realize p v

structure PositiveFormula (α : Type) where
  witnesses : ℕ
  matrix : PositiveMatrix (α ⊕ Fin witnesses)

def PositiveFormula.Realize {α : Type} (f : PositiveFormula α) (p : ℕ) (v : α → ℕ) : Prop :=
  ∃ w : Fin f.witnesses → ℕ, f.matrix.Realize p (Sum.elim v w)

/-- On ordered inputs the symmetric relation recovers its directed version. -/
theorem oriented_of_pDiv {p a b : ℕ} (hp : 0 < p) (hab : a ≤ b) :
    PDiv p a b ↔ ∃ j, b = a * p ^ j := by
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨j, h⟩)
  · exact h
  · have hba : b ≤ a := h ▸ Nat.le_mul_of_pos_right b (pow_pos hp j)
    exact ⟨0, by simp [Nat.le_antisymm hba hab]⟩

end Fpt.PPV
