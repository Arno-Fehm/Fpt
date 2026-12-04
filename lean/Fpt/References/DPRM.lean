import Fpt.References.Pheidas
import Mathlib.NumberTheory.Dioph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Diophantine relations and their translation to the positive existential
language of Section 2.4. Mathlib represents Diophantine sets by integer
polynomials with an arbitrary type of auxiliary variables. Only the finitely
many variables occurring in the polynomial need witnesses. -/

namespace Fpt.DPRM
open PPV

inductive NatExpr (α : Type) where
  | var (i : α)
  | lit (n : ℕ)
  | op (times : Bool) (s t : NatExpr α)

namespace NatExpr
variable {α β : Type}

def value (v : α → ℕ) : NatExpr α → ℕ
  | .var i => v i
  | .lit n => n
  | .op m a b => if m then a.value v*b.value v else a.value v+b.value v

def vars : NatExpr α → List α
  | .var i => [i]
  | .lit _ => []
  | .op _ a b => a.vars ++ b.vars

theorem value_congr (s : NatExpr α) {v w : α → ℕ} (h : ∀ i ∈ s.vars, v i = w i) :
    s.value v = s.value w := by
  induction s with
  | var i => exact h i (by simp [vars])
  | lit n => rfl
  | op m a b ha hb =>
    rw [value,value,ha (fun i hi => h i (List.mem_append_left _ hi)),
      hb (fun i hi => h i (List.mem_append_right _ hi))]

def numeral : ℕ → AddTerm α
  | 0 => .zero
  | n+1 => .add (numeral n) .one

@[simp] theorem eval_numeral (v : α → ℕ) (n : ℕ) : (numeral n).eval v = n := by
  induction n <;> simp [numeral, AddTerm.eval, *]

def liftTerm {m : ℕ} (s : AddTerm β) : AddTerm (β ⊕ Fin m) :=
  s.substitute fun b => .var (.inl b)

@[simp] theorem eval_lift {m : ℕ} (s : AddTerm β) (v : β → ℕ) (w : Fin m → ℕ) :
    (liftTerm s).eval (Sum.elim v w) = s.eval v := by simp [liftTerm,AddTerm.eval]

def opFormula (times : Bool) (a b c : AddTerm β) : PositiveFormula β :=
  if times then multiplication.call ![a,b,c] else PositiveFormula.atom (.eqn c (.add a b))

theorem realize_op (m : Bool) (a b c : AddTerm β) {p : ℕ} (hp : 1 < p) (v : β → ℕ) :
    (opFormula m a b c).Realize p v ↔
    c.eval v = (if m then a.eval v*b.eval v else a.eval v+b.eval v) := by
  cases m
  · simp [opFormula,PositiveMatrix.Realize,AddTerm.eval]
  · simp only [opFormula,ite_true,PositiveFormula.realize_call]
    have he : (fun i => (![a,b,c] i).eval v) = ![a.eval v,b.eval v,c.eval v] := by
      funext i
      fin_cases i <;> rfl
    rw [he,realize_multiplication hp]

def graph : NatExpr α → {β : Type} → (α → AddTerm β) → AddTerm β → PositiveFormula β
  | .var i, _, v, z => PositiveFormula.atom (.eqn z (v i))
  | .lit n, _, _, z => PositiveFormula.atom (.eqn z (numeral n))
  | .op m a b, _, v, z =>
    let x : AddTerm (_ ⊕ Fin 2) := .var (.inr 0)
    let y : AddTerm (_ ⊕ Fin 2) := .var (.inr 1)
    ((a.graph (liftTerm ∘ v) x).conj ((b.graph (liftTerm ∘ v) y).conj
      (opFormula m x y (liftTerm z)))).quantify

theorem realize_graph (s : NatExpr α) (t : α → AddTerm β) (z : AddTerm β)
    {p : ℕ} (hp : 1<p) (v : β → ℕ) :
    (s.graph t z).Realize p v ↔ z.eval v = s.value (fun i => (t i).eval v) := by
  induction s generalizing β with
  | var i => simp [graph,value,PositiveMatrix.Realize]
  | lit n => simp [graph,value,PositiveMatrix.Realize]
  | op m a b ha hb =>
    simp only [graph,PositiveFormula.realize_quantify,PositiveFormula.realize_conj,
      ha,hb,realize_op _ _ _ _ hp,Function.comp_apply,eval_lift,AddTerm.eval,Sum.elim_inr,value]
    constructor
    · rintro ⟨w,hx,hy,h⟩
      simpa only [hx,hy] using h
    · intro h
      exact ⟨![a.value (fun i => (t i).eval v),b.value (fun i => (t i).eval v)],rfl,rfl,h⟩

end NatExpr

/-- Split the integer coefficients into two ordinary natural polynomial
expressions. Subtraction exchanges the negative and positive parts. -/
theorem split_poly {α : Type} {f : (α → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ a b : NatExpr α, ∀ v, f v = (a.value v:ℤ) - b.value v := by
  induction hf with
  | proj i => exact ⟨.var i,.lit 0,by simp [NatExpr.value]⟩
  | const z =>
    exact ⟨.lit z.toNat,.lit (-z).toNat,fun v => by change z = (z.toNat:ℤ)-(-z).toNat; omega⟩
  | sub hf hg ihf ihg =>
    obtain ⟨a,b,hab⟩ := ihf
    obtain ⟨c,d,hcd⟩ := ihg
    exact ⟨.op false a d,.op false b c,fun v => by simp [NatExpr.value,hab,hcd]; ring⟩
  | mul hf hg ihf ihg =>
    obtain ⟨a,b,hab⟩ := ihf
    obtain ⟨c,d,hcd⟩ := ihg
    exact ⟨.op false (.op true a c) (.op true b d),.op false (.op true a d) (.op true b c),
      fun v => by simp [NatExpr.value,hab,hcd]; ring⟩

private def equalExpr {α β : Type} (a b : NatExpr α) (t : α → AddTerm β) : PositiveFormula β :=
  let z : AddTerm (β ⊕ Fin 1) := .var (.inr 0)
  ((a.graph (NatExpr.liftTerm ∘ t) z).conj (b.graph (NatExpr.liftTerm ∘ t) z)).quantify

private theorem realize_equalExpr {α β : Type} (a b : NatExpr α) (t : α → AddTerm β)
    {p : ℕ} (hp : 1<p) (v : β → ℕ) : (equalExpr a b t).Realize p v ↔
      a.value (fun i => (t i).eval v) = b.value (fun i => (t i).eval v) := by
  simp only [equalExpr,PositiveFormula.realize_quantify,PositiveFormula.realize_conj,
    NatExpr.realize_graph _ _ _ hp,Function.comp_apply,NatExpr.eval_lift,AddTerm.eval,Sum.elim_inr]
  constructor
  · rintro ⟨w,ha,hb⟩
    exact ha.symm.trans hb
  · exact fun h => ⟨fun _ => _,rfl,h⟩

theorem positive_of_dioph {α : Type} {S : Set (α → ℕ)} (hS : Dioph S) :
    ∃ f : PositiveFormula α, ∀ (p : ℕ), 1<p → ∀ v : α → ℕ, f.Realize p v ↔ v ∈ S := by
  classical
  obtain ⟨β,P,hP⟩ := hS
  obtain ⟨a,b,hab⟩ := split_poly P.isPoly
  let L : List β := (a.vars ++ b.vars).filterMap (Sum.elim (fun _ => none) some)
  let idx := fun i : β => (⟨L.idxOf i,Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩ : Fin (L.length+1))
  let t : α ⊕ β → AddTerm (α ⊕ Fin (L.length+1)) :=
    Sum.elim (fun i => .var (.inl i)) (fun i => .var (.inr (idx i)))
  refine ⟨(equalExpr a b t).quantify,fun p hp v => ?_⟩
  rw [PositiveFormula.realize_quantify,hP]
  simp only [realize_equalExpr _ _ _ hp]
  constructor
  · rintro ⟨w,h⟩
    refine ⟨w ∘ idx,?_⟩
    rw [hab]
    change _ = _ at h
    have hrep : (fun i => (t i).eval (Sum.elim v w)) = Sum.elim v (w ∘ idx) := by
      funext i
      cases i <;> rfl
    rw [hrep] at h
    simp [h]
  · rintro ⟨w,hw⟩
    let w' := fun i : Fin (L.length+1) => if hi : i.val < L.length then w L[i.val] else 0
    have rep (i : α ⊕ β) (h : i ∈ a.vars ++ b.vars) :
        (t i).eval (Sum.elim v w') = Sum.elim v w i := by
      cases i with
      | inl i => rfl
      | inr i =>
        have hi : i ∈ L := List.mem_filterMap.mpr ⟨.inr i,h,rfl⟩
        change w' (idx i) = w i
        have hl := List.idxOf_lt_length_iff.mpr hi
        simp [w',idx,hl,List.getElem_idxOf hl]
    refine ⟨w',?_⟩
    rw [a.value_congr (fun i hi => rep i (List.mem_append_left _ hi)),
      b.value_congr (fun i hi => rep i (List.mem_append_right _ hi))]
    rw [hab, sub_eq_zero] at hw
    exact_mod_cast hw

/-- The numerical exponent formula used in the synchronized Frobenius test.
The exponential input is Matiyasevič's theorem in Mathlib. -/
theorem exponent_formula (p : ℕ) :
    ∃ E : PositiveFormula (Fin 2), ∀ {q : ℕ}, 1<q → ∀ n m : ℕ,
      E.Realize q ![n,m] ↔ m=p^n := by
  let S : Set (Fin 2 → ℕ) := {v | v 1=p^(v 0)}
  have hS : Dioph S := Dioph.eq_dioph (Dioph.proj_dioph 1)
    (Dioph.pow_dioph (Dioph.const_dioph p) (Dioph.proj_dioph 0))
  obtain ⟨E,hE⟩ := positive_of_dioph hS
  exact ⟨E,fun h n m => hE _ h ![n,m]⟩

/-- The numerical size relation in the ordinary power formula. -/
theorem power_size_formula (p Q : ℕ) :
    ∃ R : PositiveFormula (Fin 4), ∀ {q : ℕ}, 1<q → ∀ n C m e : ℕ,
      R.Realize q ![n,C,m,e] ↔ e=m*n ∧ C+n*Q<(p^m-5)*Q := by
  let S : Set (Fin 4 → ℕ) := {v | v 3=v 2*v 0 ∧ v 1+v 0*Q<(p^(v 2)-5)*Q}
  have hS : Dioph S := Dioph.inter
    (Dioph.eq_dioph (Dioph.proj_dioph 3)
      (Dioph.mul_dioph (Dioph.proj_dioph 2) (Dioph.proj_dioph 0)))
    (Dioph.lt_dioph (Dioph.add_dioph (Dioph.proj_dioph 1)
      (Dioph.mul_dioph (Dioph.proj_dioph 0) (Dioph.const_dioph Q)))
      (Dioph.mul_dioph (Dioph.sub_dioph
        (Dioph.pow_dioph (Dioph.const_dioph p) (Dioph.proj_dioph 2)) (Dioph.const_dioph 5))
        (Dioph.const_dioph Q)))
  obtain ⟨R,hR⟩ := positive_of_dioph hS
  exact ⟨R,fun h n C m e => hR _ h ![n,C,m,e]⟩

end Fpt.DPRM
