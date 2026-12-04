import Fpt.References.PolynomialInputs
import Mathlib.Computability.Primrec.List

/-! A finite coding of existential ring formulas. Each atomic ring term is a
sparse integer polynomial. Boolean matrices use postfix notation; free and
bound variables occupy disjoint intervals in the common natural-number alphabet. -/
namespace Fpt.RingFormulaCodes
open MvPolynomial
noncomputable section

abbrev PolyCode := List ((ℕ ⊕ ℕ) × List ℕ)
abbrev Token := (PolyCode × PolyCode) ⊕ Fin 3
abbrev Code := ℕ × List Token

def index {n w : ℕ} : Fin n ⊕ Fin w → ℕ :=
  Sum.elim Fin.val (fun j => n+j.val)

def variableTerm (n w : ℕ) (i : ℕ) : Term (Fin n ⊕ Fin w) :=
  if h : i<n then X (.inl ⟨i,h⟩)
  else if h' : i-n<w then X (.inr ⟨i-n,h'⟩) else 0

@[simp] theorem variable_index {n w : ℕ} (i : Fin n ⊕ Fin w) :
    variableTerm n w (index i) = X i := by
  cases i with
  | inl i => simp [index,variableTerm,i.isLt]
  | inr i => simp [index,variableTerm,i.isLt,Nat.not_lt.mpr (Nat.le_add_right n i.val)]

def readTerm {α : Type} (v : ℕ → Term α) (t : PolyCode) : Term α :=
  (t.map (fun a => C (Sum.elim Int.ofNat Int.negSucc a.1) * (a.2.map v).prod)).sum

private def signCode : ℤ → ℕ ⊕ ℕ
  | .ofNat n => .inl n
  | .negSucc n => .inr n

@[simp] private theorem decode_sign (z : ℤ) : Sum.elim Int.ofNat Int.negSucc (signCode z)=z := by
  cases z <;> rfl

private theorem representTerm {α : Type} (i : α → ℕ) (v : ℕ → Term α)
    (hi : ∀ x, v (i x)=X x) (f : Term α) : ∃ t : PolyCode, readTerm v t=f := by
  obtain ⟨s,hs⟩ := PolynomialInputs.represent f
  refine ⟨s.map (fun a => (signCode a.1,a.2.map i)),?_⟩
  simpa [readTerm,PolynomialInputs.term,List.map_map,Function.comp_def,hi] using hs

private def zeroMatrix {α : Type} : MatrixFormula α := .eqn 0 0

def step {α : Type} (v : ℕ → Term α) (s : List (MatrixFormula α)) : Token → List (MatrixFormula α)
  | .inl (a,b) => .eqn (readTerm v a) (readTerm v b)::s
  | .inr j =>
    let b := s.headD zeroMatrix
    let a := s.tail.headD zeroMatrix
    if j=0 then .neg b::s.tail
    else if j=1 then .conj a b::s.tail.tail else .disj a b::s.tail.tail

/-- Total decoding, with an arbitrary tautology for ill-formed input. -/
def decode (n : ℕ) (c : Code) : EFormula (Fin n) :=
  ⟨c.1,(c.2.foldl (step (variableTerm n c.1)) []).headD zeroMatrix⟩

private theorem representMatrix {α : Type} (i : α → ℕ) (v : ℕ → Term α) (hi : ∀ x, v (i x)=X x)
    (m : MatrixFormula α) : ∃ c : List Token, ∀ s, c.foldl (step v) s = m::s := by
  induction m with
  | eqn a b =>
    obtain ⟨a',ha⟩ := representTerm i v hi a
    obtain ⟨b',hb⟩ := representTerm i v hi b
    exact ⟨[.inl (a',b')],fun s => by simp [step,ha,hb]⟩
  | neg f ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a++[.inr 0],fun s => by simp [step,ha]⟩
  | conj f g ihf ihg =>
    obtain ⟨a,ha⟩ := ihf
    obtain ⟨b,hb⟩ := ihg
    exact ⟨a++b++[.inr 1],fun s => by simp [step,ha,hb]⟩
  | disj f g ihf ihg =>
    obtain ⟨a,ha⟩ := ihf
    obtain ⟨b,hb⟩ := ihg
    exact ⟨a++b++[.inr 2],fun s => by simp [step,ha,hb]⟩

theorem represent {n : ℕ} (f : EFormula (Fin n)) : ∃ c : Code, decode n c = f := by
  obtain ⟨w,m⟩ := f
  obtain ⟨c,hc⟩ := representMatrix index (variableTerm n w) variable_index m
  exact ⟨(w,c),by simp [decode,hc]⟩

end
end Fpt.RingFormulaCodes
