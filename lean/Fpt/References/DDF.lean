import Fpt.Language
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! The single-equation construction used in Daans--Dittmann--Fehm,
Remark 3.4.  Over κ(t) we use the homogenization of X^q-X-1, with
coefficients in the prime field, so no parameter has to be named. -/
namespace Fpt.DDF
open Polynomial

theorem pow_card_eq_iff_constant {k : Type} [Field k] [Fintype k] (x : RatFunc k) :
    x ^ Fintype.card k = x ↔ ∃ a : k, x = RatFunc.C a := by
  constructor
  · intro hx
    by_contra hn
    have ht := x.transcendental_of_ne_C hn
    exact (FiniteField.X_pow_card_sub_X_ne_zero k (Fintype.one_lt_card (α := k)))
      ((transcendental_iff.mp ht) _ (by simp [hx]))
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

theorem no_root {k : Type} [Field k] [Fintype k] (x : RatFunc k) :
    x ^ Fintype.card k - x - 1 ≠ 0 := by
  intro hx
  by_cases hc : ∃ a : k, x = RatFunc.C a
  · rw [(pow_card_eq_iff_constant x).mpr hc, sub_self, zero_sub] at hx
    exact one_ne_zero (neg_eq_zero.mp hx)
  · have ht := x.transcendental_of_ne_C hc
    have hp : (X ^ Fintype.card k - X - 1 : Polynomial k) = 0 :=
      (transcendental_iff.mp ht) _ (by simpa using hx)
    have hh := congrArg (fun f : Polynomial k => f.eval 0) hp
    simp [zero_pow (Fintype.card_ne_zero (α := k))] at hh

/-- Homogenized equation for a conjunction. -/
def pairEq {A : Type*} [CommRing A] (q : ℕ) (x y : A) : A :=
  x ^ q - x * y ^ (q-1) - y ^ q

theorem pairEq_zero_iff {k : Type} [Field k] [Fintype k] (x y : RatFunc k) :
    pairEq (Fintype.card k) x y = 0 ↔ x = 0 ∧ y = 0 := by
  have hq : 0 < Fintype.card k := Fintype.card_pos
  have hq' : 0 < Fintype.card k - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  by_cases hy : y = 0
  · subst y
    simp [pairEq, zero_pow hq.ne', zero_pow hq'.ne', pow_eq_zero_iff hq.ne']
  · simp only [hy, and_false, iff_false]
    intro h
    apply no_root (x / y)
    apply (mul_left_inj' (pow_ne_zero (Fintype.card k) hy)).mp
    rw [zero_mul, sub_mul, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hy), one_mul]
    have hm : x / y * y ^ Fintype.card k = x * y ^ (Fintype.card k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Fintype.card k from hq), pow_succ]
      rw [mul_comm (y ^ _), ← mul_assoc, div_mul_cancel₀ _ hy]
    simpa only [hm, pairEq] using h

/-- A single integer polynomial, with a finite block of existential witnesses. -/
structure Equation (α : Type) where
  witnesses : ℕ
  poly : Term (α ⊕ Fin witnesses)

namespace Equation
open MvPolynomial
variable {α : Type} {R : Type*} [CommRing R]

def Holds (e : Equation α) (v : α → R) : Prop :=
  ∃ w, eval₂Hom (Int.castRingHom R) (Sum.elim v w) e.poly = 0

noncomputable def equal (p r : Term α) : Equation α :=
  ⟨0, rename Sum.inl (p-r)⟩

noncomputable def unequal (p r : Term α) : Equation α :=
  ⟨1, rename Sum.inl (p-r) * X (Sum.inr 0) - 1⟩

@[simp] theorem holds_equal (p r : Term α) (v : α → R) :
    (equal p r).Holds v ↔ (MatrixFormula.eqn p r).Realize v := by
  change (∃ w : Fin 0 → R, eval₂Hom (Int.castRingHom R) (Sum.elim v w)
      (rename Sum.inl (p-r)) = 0) ↔ _
  simp only [eval₂Hom_rename, Function.comp_def, Sum.elim_inl, map_sub, sub_eq_zero,
    MatrixFormula.Realize, exists_const]

@[simp] theorem holds_unequal {K : Type*} [Field K] (p r : Term α) (v : α → K) :
    (unequal p r).Holds v ↔ ¬(MatrixFormula.eqn p r).Realize v := by
  change (∃ w : Fin 1 → K, eval₂Hom (Int.castRingHom K) (Sum.elim v w)
      (rename Sum.inl (p-r) * X (Sum.inr 0) - 1) = 0) ↔ _
  simp only [MatrixFormula.Realize, map_sub, map_mul, eval₂Hom_rename,
    eval₂Hom_X', Sum.elim_inr, map_one, sub_eq_zero, Function.comp_def, Sum.elim_inl]
  constructor
  · rintro ⟨w, hw⟩ he
    simp [he] at hw
  · intro h
    exact ⟨fun _ => _, mul_inv_cancel₀ (sub_ne_zero.mpr h)⟩

noncomputable def join (q : ℕ) (conjunction : Bool) (e f : Equation α) : Equation α :=
  let x := rename (Sum.map id (Fin.castAdd f.witnesses)) e.poly
  let y := rename (Sum.map id (Fin.natAdd e.witnesses)) f.poly
  ⟨e.witnesses + f.witnesses, if conjunction then pairEq q x y else x*y⟩

omit [CommRing R] in
private theorem left_env (v : α → R) {m n : ℕ} (w : Fin (m+n) → R) :
    (Sum.elim v w) ∘ Sum.map id (Fin.castAdd n) = Sum.elim v (w ∘ Fin.castAdd n) := by
  funext i
  cases i <;> rfl

omit [CommRing R] in
private theorem right_env (v : α → R) {m n : ℕ} (w : Fin (m+n) → R) :
    (Sum.elim v w) ∘ Sum.map id (Fin.natAdd m) = Sum.elim v (w ∘ Fin.natAdd m) := by
  funext i
  cases i <;> rfl

theorem holds_join {k : Type} [Field k] [Fintype k] (b : Bool) (e f : Equation α)
    (v : α → RatFunc k) : (e.join (Fintype.card k) b f).Holds v ↔
      if b then e.Holds v ∧ f.Holds v else e.Holds v ∨ f.Holds v := by
  cases b with
  | false =>
    change (∃ w : Fin (e.witnesses + f.witnesses) → RatFunc k,
       eval₂Hom (Int.castRingHom _) (Sum.elim v w)
         ((rename (Sum.map id (Fin.castAdd f.witnesses)) e.poly) *
          (rename (Sum.map id (Fin.natAdd e.witnesses)) f.poly)) = 0) ↔ e.Holds v ∨ f.Holds v
    simp only [Holds, map_mul, eval₂Hom_rename,
      left_env, right_env, mul_eq_zero]
    constructor
    · rintro ⟨w, h|h⟩
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩
    · rintro (⟨a, ha⟩|⟨b,hb⟩)
      · exact ⟨Fin.addCases a (fun _ => 0), Or.inl (by simpa [Function.comp_def] using ha)⟩
      · exact ⟨Fin.addCases (fun _ => 0) b, Or.inr (by simpa [Function.comp_def] using hb)⟩
  | true =>
    have hp {σ : Type} (v' : σ → RatFunc k) (x y : Term σ) :
        eval₂Hom (Int.castRingHom _) v' (pairEq (Fintype.card k) x y) =
          pairEq (Fintype.card k) (eval₂Hom (Int.castRingHom _) v' x)
            (eval₂Hom (Int.castRingHom _) v' y) := by simp [pairEq]
    change (∃ w : Fin (e.witnesses + f.witnesses) → RatFunc k,
       eval₂Hom (Int.castRingHom _) (Sum.elim v w) (pairEq (Fintype.card k)
         (rename (Sum.map id (Fin.castAdd f.witnesses)) e.poly)
         (rename (Sum.map id (Fin.natAdd e.witnesses)) f.poly)) = 0) ↔ e.Holds v ∧ f.Holds v
    simp only [Holds, hp, pairEq_zero_iff, eval₂Hom_rename, left_env, right_env]
    constructor
    · rintro ⟨w, h₁, h₂⟩
      exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b,hb⟩⟩
      exact ⟨Fin.addCases a b, by simpa [Function.comp_def] using And.intro ha hb⟩

end Equation

/-- Push negations to the atoms and combine positive and negative atomic tests. -/
noncomputable def polynomialize {α : Type} (q : ℕ) (φ : MatrixFormula α) (positive : Bool) :
    Equation α :=
  match φ with
  | .eqn s t => if positive then .equal s t else .unequal s t
  | .neg ψ => polynomialize q ψ (!positive)
  | .conj ψ χ => (polynomialize q ψ positive).join q positive (polynomialize q χ positive)
  | .disj ψ χ => (polynomialize q ψ positive).join q (!positive) (polynomialize q χ positive)

theorem polynomialize_iff {k α : Type} [Field k] [Fintype k] (φ : MatrixFormula α)
    (v : α → RatFunc k) (b : Bool) :
    (polynomialize (Fintype.card k) φ b).Holds v ↔ if b then φ.Realize v else ¬φ.Realize v := by
  classical
  induction φ generalizing b with
  | eqn s t => cases b <;> simp [polynomialize]
  | neg ψ ih => cases b <;> simp [polynomialize, ih, MatrixFormula.Realize]
  | conj ψ χ hψ hχ =>
    cases b <;> simp [polynomialize, hψ, hχ, Equation.holds_join, MatrixFormula.Realize]
    tauto
  | disj ψ χ hψ hχ =>
    cases b <;> simp [polynomialize, hψ, hχ, Equation.holds_join, MatrixFormula.Realize]

end Fpt.DDF
