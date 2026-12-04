import Fpt.Language

namespace Fpt
open MvPolynomial
noncomputable section
namespace MatrixFormula

variable {α β : Type} {R : Type*} [CommRing R]
def rename (φ : MatrixFormula α) (f : α → β) := φ.subst (fun a => X (f a))

@[simp] theorem realize_rename (φ : MatrixFormula α) (f : α → β) (v : β → R) :
    (φ.rename f).Realize v ↔ φ.Realize (v ∘ f) := by
  simp [rename, realize_subst, Function.comp_def]

end MatrixFormula

namespace EFormula

variable {α β : Type} {R : Type*} [CommRing R]

def atom (s t : Term α) : EFormula α := ⟨0, (.eqn s t : MatrixFormula α).rename Sum.inl⟩
def neAtom (s t : Term α) : EFormula α := ⟨0, (.neg (.eqn s t) : MatrixFormula α).rename Sum.inl⟩

@[simp] theorem realize_atom (s t : Term α) (v : α → R) :
    (atom s t).Realize v ↔ eval₂Hom (Int.castRingHom R) v s = eval₂Hom (Int.castRingHom R) v t := by
  simp [atom, Realize, MatrixFormula.Realize, Function.comp_def]

@[simp] theorem realize_neAtom (s t : Term α) (v : α → R) :
    (neAtom s t).Realize v ↔ eval₂Hom (Int.castRingHom R) v s ≠ eval₂Hom (Int.castRingHom R) v t := by
  simp [neAtom, Realize, MatrixFormula.Realize, Function.comp_def]

/-- Capture-avoiding substitution of ring terms for all free variables. -/
def call (φ : EFormula α) (f : α → Term β) : EFormula β :=
  ⟨φ.witnesses, φ.matrix.subst (Sum.elim (fun a => MvPolynomial.rename Sum.inl (f a))
    (fun i => X (.inr i)))⟩

@[simp] theorem realize_call (φ : EFormula α) (f : α → Term β) (v : β → R) :
    (φ.call f).Realize v ↔ φ.Realize (fun a => eval₂Hom (Int.castRingHom R) v (f a)) := by
  unfold Realize call
  apply exists_congr
  intro w
  rw [MatrixFormula.realize_subst]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> simp [eval₂Hom_rename, Function.comp_def]

def combine (useAnd : Bool) (φ ψ : EFormula α) : EFormula α :=
  let left := φ.matrix.rename (Sum.map id (Fin.castAdd ψ.witnesses))
  let right := ψ.matrix.rename (Sum.map id (Fin.natAdd φ.witnesses))
  ⟨φ.witnesses + ψ.witnesses, if useAnd then .conj left right else .disj left right⟩

omit [CommRing R] in
private theorem split_left (v : α → R) {m n : ℕ} (w : Fin (m+n) → R) :
    (Sum.elim v w) ∘ (Sum.map id (Fin.castAdd n)) = Sum.elim v (w ∘ Fin.castAdd n) := by
  funext i
  cases i <;> rfl

omit [CommRing R] in
private theorem split_right (v : α → R) {m n : ℕ} (w : Fin (m+n) → R) :
    (Sum.elim v w) ∘ (Sum.map id (Fin.natAdd m)) = Sum.elim v (w ∘ Fin.natAdd m) := by
  funext i
  cases i <;> rfl

def conj := @combine α true
def disj := @combine α false

@[simp] theorem realize_conj (φ ψ : EFormula α) (v : α → R) :
    (φ.conj ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := by
  simp only [Realize, conj, combine, ite_true, MatrixFormula.Realize,
    MatrixFormula.realize_rename, split_left, split_right]
  constructor
  · rintro ⟨w, hl, hr⟩
    exact ⟨⟨_, hl⟩, ⟨_, hr⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨Fin.addCases a b, ?_⟩
    simpa [Function.comp_def] using And.intro ha hb

@[simp] theorem realize_disj (φ ψ : EFormula α) (v : α → R) :
    (φ.disj ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := by
  simp only [Realize, disj, combine, Bool.false_eq_true, ite_false, MatrixFormula.Realize,
    MatrixFormula.realize_rename, split_left, split_right]
  constructor
  · rintro ⟨w, h|h⟩
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
  · rintro (⟨a, ha⟩|⟨b, hb⟩)
    · refine ⟨Fin.addCases a (fun _ => 0), Or.inl ?_⟩
      simpa [Function.comp_def] using ha
    · refine ⟨Fin.addCases (fun _ => 0) b, Or.inr ?_⟩
      simpa [Function.comp_def] using hb

/-- Existentially close a block of formerly free variables. -/
def quantify {m : ℕ} (φ : EFormula (α ⊕ Fin m)) : EFormula α :=
  ⟨m + φ.witnesses, φ.matrix.rename (Sum.elim
    (Sum.elim Sum.inl (fun i => Sum.inr (i.castAdd φ.witnesses)))
    (fun i => Sum.inr (i.natAdd m)))⟩

@[simp] theorem realize_quantify {m : ℕ} (φ : EFormula (α ⊕ Fin m)) (v : α → R) :
    φ.quantify.Realize v ↔ ∃ a : Fin m → R, φ.Realize (Sum.elim v a) := by
  simp only [Realize, quantify, MatrixFormula.realize_rename]
  have split (w : Fin (m + φ.witnesses) → R) :
      (Sum.elim v w) ∘ Sum.elim (Sum.elim Sum.inl (fun i : Fin m => Sum.inr (i.castAdd φ.witnesses)))
        (fun i : Fin φ.witnesses => Sum.inr (i.natAdd m)) =
      Sum.elim (Sum.elim v (w ∘ Fin.castAdd _)) (w ∘ Fin.natAdd m) := by
    funext i
    rcases i with (a|b)|c <;> rfl
  simp only [split]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, _, hw⟩
  · rintro ⟨a, b, h⟩
    exact ⟨Fin.addCases a b, by simpa [Function.comp_def] using h⟩

end EFormula
end
end Fpt
