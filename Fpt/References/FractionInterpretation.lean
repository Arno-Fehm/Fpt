import Fpt.FormulaOperations
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Quantifier-free denominator clearing, and interpreting rational
function field quantifiers as pairs of polynomial-ring quantifiers. The
translation is independent of the constant field. -/

namespace Fpt.FractionInterpretation
open MvPolynomial
noncomputable section
variable {α β : Type}

private abbrev ev {R : Type} [CommRing R] (v : β → R) (f : Term β) :=
  eval₂Hom (Int.castRingHom R) v f

private theorem term_pair (n d : α → Term β) (f : Term α) :
    ∃ a b : Term β, ∀ (K : Type) [Field K] (v : β → K), (∀ j, ev v (d j) ≠ 0) →
      ev v b ≠ 0 ∧ ev v a / ev v b = ev (fun j => ev v (n j) / ev v (d j)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,fun K _ v _ => by simp [ev]⟩
  | add f g hf hg =>
    obtain ⟨a,b,h₁⟩ := hf
    obtain ⟨c,e,h₂⟩ := hg
    refine ⟨a*e+c*b,b*e,?_⟩
    intro K _ v h
    obtain ⟨hb,ha⟩ := h₁ K v h
    obtain ⟨he,hc⟩ := h₂ K v h
    simp only [ev,map_add,map_mul] at *
    exact ⟨mul_ne_zero hb he, by rw [← ha,← hc, div_add_div _ _ hb he]; ring⟩
  | mul_X f j hf =>
    obtain ⟨a,b,hh⟩ := hf
    refine ⟨a*n j,b*d j,?_⟩
    intro K _ v h
    obtain ⟨hb,ha⟩ := hh K v h
    simp only [ev,map_mul,eval₂Hom_X'] at *
    exact ⟨mul_ne_zero hb (h j),by rw [←ha,div_mul_div_comm]⟩

private theorem clear_matrix (n d : α → Term β) (f : MatrixFormula α) :
    ∃ g : MatrixFormula β, ∀ (K : Type) [Field K] (v : β → K), (∀ j, ev v (d j) ≠ 0) →
      (g.Realize v ↔ f.Realize (fun j => ev v (n j) / ev v (d j))) := by
  induction f with
  | eqn s t =>
    obtain ⟨a,b,h₁⟩ := term_pair n d s
    obtain ⟨c,e,h₂⟩ := term_pair n d t
    refine ⟨.eqn (a*e) (c*b),?_⟩
    intro K _ v h
    obtain ⟨hb,ha⟩ := h₁ K v h
    obtain ⟨he,hc⟩ := h₂ K v h
    simp only [MatrixFormula.Realize,map_mul]
    exact (div_eq_div_iff hb he).symm.trans (by rw [ha,hc])
  | neg f hf =>
    obtain ⟨f,hf⟩ := hf
    exact ⟨.neg f,fun K _ v h => not_congr (hf K v h)⟩
  | conj f g hf hg =>
    obtain ⟨f,hf⟩ := hf
    obtain ⟨g,hg⟩ := hg
    exact ⟨.conj f g,fun K _ v h => and_congr (hf K v h) (hg K v h)⟩
  | disj f g hf hg =>
    obtain ⟨f,hf⟩ := hf
    obtain ⟨g,hg⟩ := hg
    exact ⟨.disj f g,fun K _ v h => or_congr (hf K v h) (hg K v h)⟩

private def numer {m} : α ⊕ Fin m → Term (α ⊕ Fin (m+m)) :=
  Sum.elim (fun j => X (.inl j)) (fun j => X (.inr (j.castAdd m)))

private def denom {m} : α ⊕ Fin m → Term (α ⊕ Fin (m+m)) :=
  Sum.elim (fun _ => 1) (fun j => X (.inr (Fin.natAdd m j)))

private def nonzero (l : List (Term β)) : MatrixFormula β :=
  l.foldr (fun t a => .conj (.neg (.eqn t 0)) a) (.eqn 0 0)

private theorem nonzero_iff {R : Type} [CommRing R] (l : List (Term β)) (v : β → R) :
    (nonzero l).Realize v ↔ ∀ t ∈ l, ev v t ≠ 0 := by
  induction l with
  | nil => simp [nonzero,MatrixFormula.Realize]
  | cons t l ih =>
    change ((MatrixFormula.neg (.eqn t 0)).Realize v ∧ (nonzero l).Realize v) ↔ _
    simp [MatrixFormula.Realize,ih,ev]

/-- A uniform polynomial-ring formula for the original formula on inputs
from the polynomial subring. Positivity of a cleared equation is preserved
even though testing a denominator is allowed to use an inequation. -/
def ringify (φ : EFormula α) : EFormula α :=
  let g := (clear_matrix numer denom φ.matrix).choose
  ⟨φ.witnesses+φ.witnesses,.conj (nonzero (List.ofFn fun j : Fin φ.witnesses => denom (Sum.inr j))) g⟩

theorem ringify_iff (φ : EFormula α) (k : Type) [Field k] (v : α → Polynomial k) :
    (ringify φ).Realize v ↔ φ.Realize (algebraMap (Polynomial k) (RatFunc k) ∘ v) := by
  let i := algebraMap (Polynomial k) (RatFunc k)
  let m := φ.witnesses
  let g := (clear_matrix numer denom φ.matrix).choose
  have h (w : Fin (m+m) → Polynomial k) :
      (nonzero (List.ofFn (fun j : Fin m => denom (α := α) (Sum.inr j)))).Realize (Sum.elim v w) ↔
      ∀ j : Fin m, w (Fin.natAdd m j) ≠ 0 := by
    simp [nonzero_iff,denom,ev]
  have hm (w : Fin (m+m) → Polynomial k) (hw : ∀ j : Fin m, w (Fin.natAdd m j) ≠ 0) :
      g.Realize (Sum.elim v w) ↔ φ.matrix.Realize
      (Sum.elim (i ∘ v) (fun j => i (w (j.castAdd m)) / i (w (Fin.natAdd m j)))) := by
    let env := i ∘ Sum.elim v w
    have hd (j : α ⊕ Fin m) : ev env (denom j) ≠ 0 := by
      cases j with
      | inl j => simp [ev,denom]
      | inr j => simpa [denom,ev,env,i] using RatFunc.algebraMap_ne_zero (hw j)
    have hh := (clear_matrix numer denom φ.matrix).choose_spec (RatFunc k) env hd
    apply (g.realize_congr i (RatFunc.algebraMap_injective k) _).symm.trans
    apply hh.trans
    apply iff_of_eq
    apply congrArg φ.matrix.Realize
    funext j
    cases j <;> simp only [numer,denom,ev,eval₂Hom_X',map_one,Sum.elim_inl,Sum.elim_inr,div_one,env,Function.comp_apply,m]
  change (∃ w : Fin (m+m) → Polynomial k, _ ∧ g.Realize (Sum.elim v w)) ↔ _
  constructor
  · rintro ⟨w,hg,ht⟩
    exact ⟨_,(hm w ((h w).mp hg)).mp ht⟩
  · rintro ⟨w,hw⟩
    let a : Fin (m+m) → Polynomial k := Fin.addCases (fun j => (w j).num) (fun j => (w j).denom)
    have hn (j : Fin m) : a (j.castAdd m) = (w j).num := Fin.addCases_left _
    have hd (j : Fin m) : a (Fin.natAdd m j) = (w j).denom := Fin.addCases_right _
    have hne (j : Fin m) : a (Fin.natAdd m j) ≠ 0 := by rw [hd]; exact (w j).denom_ne_zero
    refine ⟨a,(h a).mpr hne,(hm a hne).mpr ?_⟩
    have he : (fun j : Fin m => i (a (j.castAdd m)) / i (a (Fin.natAdd m j))) = w := by
      funext j; rw [hn,hd]; exact RatFunc.num_div_denom _
    rwa [he]

end
end Fpt.FractionInterpretation
