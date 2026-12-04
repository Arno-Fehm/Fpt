import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation

/-! Existential formulas in the ring language. Terms are integer polynomials; a
quantifier-free matrix is a finite Boolean combination of equations. The number
of witnesses in the prenex representation is exposed for Corollary 1.4. -/

namespace Fpt

abbrev Term (α : Type) := MvPolynomial α ℤ

inductive MatrixFormula (α : Type) where
  | eqn (s t : Term α)
  | neg (φ : MatrixFormula α)
  | conj (φ ψ : MatrixFormula α)
  | disj (φ ψ : MatrixFormula α)

namespace MatrixFormula
variable {α β : Type} {R S : Type*} [CommRing R] [CommRing S]

def Realize (v : α → R) : MatrixFormula α → Prop
  | .eqn s t => MvPolynomial.eval₂Hom (Int.castRingHom R) v s =
      MvPolynomial.eval₂Hom (Int.castRingHom R) v t
  | .neg φ => ¬φ.Realize v
  | .conj φ ψ => φ.Realize v ∧ ψ.Realize v
  | .disj φ ψ => φ.Realize v ∨ ψ.Realize v

noncomputable def subst (f : α → Term β) : MatrixFormula α → MatrixFormula β
  | .eqn s t => .eqn (MvPolynomial.bind₁ f s) (MvPolynomial.bind₁ f t)
  | .neg φ => .neg (φ.subst f)
  | .conj φ ψ => .conj (φ.subst f) (ψ.subst f)
  | .disj φ ψ => .disj (φ.subst f) (ψ.subst f)

theorem realize_congr (φ : MatrixFormula α) (g : R →+* S) (hg : Function.Injective g)
    (v : α → R) : φ.Realize (g ∘ v) ↔ φ.Realize v := by
  induction φ with
  | eqn s t =>
    have h (a : Term α) : MvPolynomial.eval₂Hom (Int.castRingHom S) (g ∘ v) a =
        g (MvPolynomial.eval₂Hom (Int.castRingHom R) v a) := by
      have he : MvPolynomial.eval₂Hom (Int.castRingHom S) (g ∘ v) =
          g.comp (MvPolynomial.eval₂Hom (Int.castRingHom R) v) := by
        ext <;> simp
      exact DFunLike.congr_fun he a
    simp only [Realize, h, hg.eq_iff]
  | neg _ ih => exact not_congr ih
  | conj _ _ h₁ h₂ => exact and_congr h₁ h₂
  | disj _ _ h₁ h₂ => exact or_congr h₁ h₂

theorem realize_subst (φ : MatrixFormula α) (f : α → Term β) (v : β → R) :
    (φ.subst f).Realize v ↔ φ.Realize (fun a => MvPolynomial.eval₂Hom (Int.castRingHom R) v (f a)) := by
  induction φ with
  | eqn s t =>
    simp only [subst, Realize, MvPolynomial.eval₂Hom_bind₁]
  | neg _ ih => exact not_congr ih
  | conj _ _ h₁ h₂ => exact and_congr h₁ h₂
  | disj _ _ h₁ h₂ => exact or_congr h₁ h₂

end MatrixFormula

structure EFormula (α : Type) where
  witnesses : ℕ
  matrix : MatrixFormula (α ⊕ Fin witnesses)

namespace EFormula
variable {α β : Type} {R S : Type*} [CommRing R] [CommRing S]

def Realize (φ : EFormula α) (v : α → R) : Prop :=
  ∃ w : Fin φ.witnesses → R, φ.matrix.Realize (Sum.elim v w)

theorem map_realize (φ : EFormula α) (g : R →+* S) (hg : Function.Injective g)
    {v : α → R} (h : φ.Realize v) : φ.Realize (g ∘ v) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨g ∘ w, ?_⟩
  convert (φ.matrix.realize_congr g hg (Sum.elim v w)).mpr hw using 2
  funext i
  cases i <;> rfl

end EFormula

abbrev BinaryFormula := EFormula (Fin 2)

def BinaryFormula.Holds {R : Type*} [CommRing R] (φ : BinaryFormula) (x u : R) : Prop :=
  φ.Realize ![x, u]

end Fpt
