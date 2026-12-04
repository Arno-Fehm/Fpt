import Fpt.Section01.Statements
import Fpt.Section01.FiniteDescent
import Fpt.FormulaOperations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Section 1.1. Polynomial and rational subrings, and Corollary 1.5.
The hypotheses below refer to the *same* formula in all finite constant
fields; this is stronger than having a different definition in each field. -/
namespace Fpt

open Polynomial MvPolynomial
noncomputable section

/-- The fraction-field formula ψ of §1.1. Variable 0 is x, variable 1 is u;
the single extra variable is the nonzero denominator. -/
def fractionFormula (φ : BinaryFormula) : BinaryFormula :=
  let x : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inl 0)
  let u : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inl 1)
  let y : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inr 0)
  (((EFormula.neAtom y 0).conj (φ.call ![y,u])).conj (φ.call ![x*y,u])).quantify

theorem fractionFormula_iff (φ : BinaryFormula) {A : Type*} [CommRing A] (x u : A) :
    (fractionFormula φ).Holds x u ↔ ∃ y : A, y ≠ 0 ∧ φ.Holds y u ∧ φ.Holds (x*y) u := by
  have evalPair {ι : Type} (v : ι → A) (r s : Term ι) :
      (fun i => MvPolynomial.eval₂ (Int.castRingHom A) v (![r,s] i)) =
        ![MvPolynomial.eval₂ (Int.castRingHom A) v r, MvPolynomial.eval₂ (Int.castRingHom A) v s] := by
    funext i
    fin_cases i <;> rfl
  simp [fractionFormula, BinaryFormula.Holds, evalPair, EFormula.realize_call]
  constructor
  · rintro ⟨w, ⟨h0, h1⟩, h2⟩
    exact ⟨w 0, h0, h1, h2⟩
  · rintro ⟨y, h0, h1, h2⟩
    exact ⟨fun _ => y, ⟨h0,h1⟩, h2⟩

theorem defines_generated_field {p : ℕ} {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (κ : Type) [Field κ] [Finite κ] [CharP κ p] (x u : RatFunc κ) :
    (fractionFormula φ).Holds x u ↔ x ∈ IntermediateField.adjoin κ {u} := by
  rw [fractionFormula_iff]
  simp only [h κ, polyRing_frac]

theorem BinaryFormula.map_holds {R S : Type*} [Field R] [Field S] {φ : BinaryFormula} {x u : R}
    (i : R →+* S) (h : φ.Holds x u) : φ.Holds (i x) (i u) := by
  have he : i ∘ ![x,u] = ![i x,i u] := by funext j; fin_cases j <;> rfl
  simpa only [BinaryFormula.Holds, he] using φ.map_realize i i.injective h

/-- An existential formula true in the union has a realization in one finite stage. -/
theorem descend_realization {α : Type} [Fintype α] (φ : EFormula α)
    (k L : Type) [Field k] [Finite k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (v : α → RatFunc L) (truth : φ.Realize v) :
    ∃ E : IntermediateField k L, Finite E ∧ ∃ a : α → RatFunc E,
      (∀ i, liftConstants E.val.toRingHom (a i) = v i) ∧ φ.Realize a := by
  obtain ⟨w, hw⟩ := truth
  obtain ⟨E, hfin, _, vals, hvals⟩ := finiteStage k (Sum.elim v w) (0 : Polynomial L)
  let i := liftConstants E.val.toRingHom
  refine ⟨E, hfin, vals ∘ Sum.inl, fun j => hvals (.inl j), vals ∘ Sum.inr, ?_⟩
  apply (φ.matrix.realize_congr i i.injective _).mp
  have he : i ∘ Sum.elim (vals ∘ Sum.inl) (vals ∘ Sum.inr) = Sum.elim v w := by
    funext j
    cases j with
    | inl a => exact hvals (.inl a)
    | inr b => exact hvals (.inr b)
  rwa [he]

/-- Corollary 1.5. No finiteness restriction on the algebraic extension L. -/
theorem algebraic_constants {p : ℕ} [Fact p.Prime] {φ : BinaryFormula}
    (hmain : DefinesPolyRing p φ) (L : Type) [Field L] [CharP L p]
    [Algebra (ZMod p) L] [Algebra.IsAlgebraic (ZMod p) L] (x u : RatFunc L) :
    φ.Holds x u ↔ InPolyRing x u := by
  constructor
  · intro h
    obtain ⟨E, hfin, a, ha, hφ⟩ := descend_realization φ (ZMod p) L ![x,u] h
    let : Finite E := hfin
    have hpair : ![a 0,a 1] = a := by funext j; fin_cases j <;> rfl
    have hs : InPolyRing (a 0) (a 1) := (hmain E _ _).mp (by simpa only [BinaryFormula.Holds, hpair] using hφ)
    simpa only [ha, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hs.map E.val.toRingHom
  · rintro ⟨f, rfl⟩
    obtain ⟨E, hfin, ⟨f', hf⟩, a, ha⟩ := finiteStage (ZMod p) (fun _ : Unit => u) f
    let : Finite E := hfin
    have hs := (hmain E (aeval (a ()) f') (a ())).mpr ⟨f', rfl⟩
    have hh := BinaryFormula.map_holds (liftConstants E.val.toRingHom) hs
    simpa only [liftConstants_aeval, hf, ha] using hh

end
end Fpt
