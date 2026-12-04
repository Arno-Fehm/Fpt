import Fpt.FormulaOperations
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.ModelTheory.Complexity

/-! Translation between integer polynomials with Boolean matrices and Mathlib's
first-order ring language. The displayed block of witnesses is the existential
prefix of the translated formula. -/
namespace Fpt
noncomputable section
open FirstOrder
open FirstOrder.Language
variable {α : Type} {R : Type*} [CommRing R] [Ring.CompatibleRing R]

/-- A ring term representing a polynomial with integer coefficients. -/
def Term.toMathlib (p : Term α) : Language.ring.Term α :=
  Ring.termOfFreeCommRing ((freeCommRingEquivMvPolynomialInt α).symm p)

@[simp] theorem Term.realize_toMathlib (p : Term α) (v : α → R) :
    p.toMathlib.realize v = MvPolynomial.eval₂Hom (Int.castRingHom R) v p := by
  rw [toMathlib,Ring.realize_termOfFreeCommRing]
  apply DFunLike.congr_fun (f := (FreeCommRing.lift v).comp (freeCommRingEquivMvPolynomialInt α).symm.toRingHom)
    (g := MvPolynomial.eval₂Hom (Int.castRingHom R) v)
  ext <;> simp [freeCommRingEquivMvPolynomialInt]

/-- Bound coordinates of a quantifier-free matrix become de Bruijn levels. -/
def MatrixFormula.toMathlib {n : ℕ} : MatrixFormula (α ⊕ Fin n) → Language.ring.BoundedFormula α n
  | .eqn s t => s.toMathlib.bdEqual t.toMathlib
  | .neg φ => φ.toMathlib.not
  | .conj φ ψ => φ.toMathlib ⊓ ψ.toMathlib
  | .disj φ ψ => φ.toMathlib ⊔ ψ.toMathlib

theorem MatrixFormula.toMathlib_isQF {n : ℕ} (φ : MatrixFormula (α ⊕ Fin n)) :
    φ.toMathlib.IsQF := by
  induction φ with
  | eqn s t => exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | neg _ ih => exact ih.not
  | conj _ _ h₁ h₂ => exact h₁.inf h₂
  | disj _ _ h₁ h₂ => exact h₁.sup h₂

@[simp] theorem MatrixFormula.realize_toMathlib {n : ℕ} (φ : MatrixFormula (α ⊕ Fin n))
    (v : α → R) (w : Fin n → R) : φ.toMathlib.Realize v w ↔ φ.Realize (Sum.elim v w) := by
  induction φ with
  | eqn s t => simp [toMathlib,Realize]
  | neg _ ih => simp [toMathlib,Realize,ih]
  | conj _ _ h₁ h₂ => simp [toMathlib,Realize,h₁,h₂]
  | disj _ _ h₁ h₂ => simp [toMathlib,Realize,h₁,h₂]

/-- Close exactly the witness variables by existential quantifiers. -/
def EFormula.toMathlib (φ : EFormula α) : Language.ring.Formula α := φ.matrix.toMathlib.exs

private theorem exs_isExistential {n : ℕ} (φ : Language.ring.BoundedFormula α n)
    (h : φ.IsExistential) : φ.exs.IsExistential := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih φ.ex h.ex

theorem EFormula.toMathlib_isExistential (φ : EFormula α) : φ.toMathlib.IsExistential :=
  exs_isExistential _ φ.matrix.toMathlib_isQF.isExistential

@[simp] theorem EFormula.realize_toMathlib (φ : EFormula α) (v : α → R) :
    φ.toMathlib.Realize v ↔ φ.Realize v := by
  simp only [toMathlib,BoundedFormula.realize_exs,MatrixFormula.realize_toMathlib,Realize]

namespace MathlibLanguage

/-- Interpret a native term in the polynomial ring on its variables. -/
def polynomialOfTerm (t : Language.ring.Term α) : Term α :=
  letI := Ring.compatibleRingOfRing (Term α)
  t.realize MvPolynomial.X

@[simp] theorem eval_polynomialOfTerm (t : Language.ring.Term α) (v : α → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) v (polynomialOfTerm t) = t.realize v := by
  let := Ring.compatibleRingOfRing (Term α)
  induction t with
  | var => simp [polynomialOfTerm,Language.Term.realize]
  | func f ts ih =>
    cases f <;> simp [polynomialOfTerm,Language.Term.realize] at ih ⊢ <;> simp [← ih]
    exact map_neg (MvPolynomial.eval₂Hom (Int.castRingHom R) v) _

universe u

private theorem matrix_of_qf {n : ℕ} {ψ : Language.ring.BoundedFormula α n} (h : ψ.IsQF) :
    ∃ q : MatrixFormula (α ⊕ Fin n), ∀ (K : Type u) [CommRing K] [Ring.CompatibleRing K]
      (v : α → K) (w : Fin n → K), q.Realize (Sum.elim v w) ↔ ψ.Realize v w := by
  induction h with
  | falsum =>
    exact ⟨.neg (.eqn 0 0),fun _ _ _ _ _ => by simp [MatrixFormula.Realize,BoundedFormula.Realize]⟩
  | of_isAtomic hat =>
    cases hat with
    | equal s t =>
      exact ⟨.eqn (polynomialOfTerm s) (polynomialOfTerm t),fun _ _ _ _ _ => by
        simp [MatrixFormula.Realize]⟩
    | rel r _ => exact nomatch r
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨q,hq⟩ := ih₁
    obtain ⟨r,hr⟩ := ih₂
    refine ⟨.disj (.neg q) r,fun K _ _ v w => ?_⟩
    rw [MatrixFormula.Realize,MatrixFormula.Realize,hq,hr,BoundedFormula.realize_imp,imp_iff_not_or]

private def lastVar {n : ℕ} : α ⊕ Fin (n+1) → (α ⊕ Fin n) ⊕ Fin 1 :=
  Sum.elim (fun a => .inl (.inl a)) (Fin.lastCases (.inr 0) (fun i => .inl (.inr i)))

/-- Bind the last de Bruijn level and preserve the remaining free variables. -/
private def bindLast {n : ℕ} (ψ : EFormula (α ⊕ Fin (n+1))) : EFormula (α ⊕ Fin n) :=
  (ψ.call (fun j => MvPolynomial.X (lastVar j))).quantify

omit [Ring.CompatibleRing R] in
private theorem realize_bindLast {n : ℕ} (ψ : EFormula (α ⊕ Fin (n+1))) (v : α → R) (w : Fin n → R) :
    (bindLast ψ).Realize (Sum.elim v w) ↔ ∃ z, ψ.Realize (Sum.elim v (Fin.snoc w z)) := by
  rw [bindLast,EFormula.realize_quantify]
  simp only [EFormula.realize_call,MvPolynomial.eval₂Hom_X']
  have he (s : Fin 1 → R) : (fun j => Sum.elim (Sum.elim v w) s (lastVar j)) =
      Sum.elim v (Fin.snoc w (s 0)) := by
    funext j
    rcases j with a|i
    · rfl
    · induction i using Fin.lastCases <;> simp [lastVar]
  simp only [he]
  exact ⟨fun ⟨s,hs⟩ => ⟨s 0,hs⟩,fun ⟨z,hz⟩ => ⟨fun _ => z,hz⟩⟩

private theorem bounded_of_existential {n : ℕ} {ψ : Language.ring.BoundedFormula α n} (h : ψ.IsExistential) :
    ∃ φ : EFormula (α ⊕ Fin n), ∀ (K : Type u) [CommRing K] [Ring.CompatibleRing K]
      (v : α → K) (w : Fin n → K), φ.Realize (Sum.elim v w) ↔ ψ.Realize v w := by
  induction h with
  | of_isQF h =>
    obtain ⟨q,hq⟩ := matrix_of_qf.{u} h
    refine ⟨⟨0,q.rename Sum.inl⟩,fun K _ _ v w => ?_⟩
    simpa [EFormula.Realize,Function.comp_def] using hq K v w
  | ex _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨bindLast q,fun K _ _ v w => ?_⟩
    simp only [realize_bindLast,BoundedFormula.realize_ex,hq]

/-- Every native existential ring formula admits an integer-polynomial
presentation with the same realization, uniformly in the commutative ring. -/
theorem exists_presentation {ψ : Language.ring.Formula α} (h : ψ.IsExistential) :
    ∃ φ : EFormula α, ∀ (K : Type u) [CommRing K] [Ring.CompatibleRing K] (v : α → K),
      φ.Realize v ↔ ψ.Realize v := by
  obtain ⟨q,hq⟩ := bounded_of_existential.{u} h
  let drop : α ⊕ Fin 0 → α := Sum.elim id Fin.elim0
  refine ⟨q.call (fun j => MvPolynomial.X (drop j)),fun K _ _ v => ?_⟩
  simp only [EFormula.realize_call,MvPolynomial.eval₂Hom_X']
  have he : (fun j => v (drop j)) = Sum.elim v (Fin.elim0 : _ → K) := by
    funext j
    rcases j with a|i
    · rfl
    · exact i.elim0
  rw [he,hq K v]
  rfl

end MathlibLanguage

end
end Fpt
