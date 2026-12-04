import Fpt.FormulaOperations
import Fpt.References.PPV
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The X-adic interpretation of natural numbers in a polynomial ring.
This is the interpretation in Pasten--Pheidas--Vidaux, §§7.1--7.2.
The supplied symmetric Frobenius formula is their separate input
(Theorem 4.2); its arguments need only be nonzero polynomials. -/
namespace Fpt.PPV.PolynomialRing
noncomputable section
open Polynomial
variable {k : Type} [Field k]

abbrev ord (f : Polynomial k) := f.rootMultiplicity 0

theorem ord_X_pow (n : ℕ) : ord (X^n : Polynomial k) = n := by
  simpa using rootMultiplicity_X_sub_C_pow (0 : k) n

theorem ord_pow {f : Polynomial k} (hf : f ≠ 0) (n : ℕ) : ord (f^n) = ord f * n := by
  induction n with
  | zero => simp [ord]
  | succ n ih =>
    rw [pow_succ]
    exact (rootMultiplicity_mul (x := 0) (mul_ne_zero (pow_ne_zero n hf) hf)).trans (by
      change ord (f^n)+ord f=ord f*(n+1)
      rw [ih,Nat.mul_succ])

private theorem ord_unit {f : Polynomial k} (h : IsCoprime X f) : ord f = 0 := by
  apply rootMultiplicity_eq_zero
  intro hr
  apply ((Polynomial.irreducible_X (R := k)).coprime_iff_not_dvd.mp h)
  simpa using (Polynomial.dvd_iff_isRoot.mpr hr)

private theorem unit_ne {f : Polynomial k} (h : IsCoprime X f) : f ≠ 0 :=
  fun hz => ((Polynomial.irreducible_X (R := k)).coprime_iff_not_dvd.mp h) (hz ▸ dvd_zero _)

def EqualOrder {R : Type} [CommRing R] (t x y : R) :=
  ∃ u v : R, IsCoprime t u ∧ IsCoprime t v ∧ u*x=v*y

theorem equalOrder_iff {x y : Polynomial k} (hx : x ≠ 0) (hy : y ≠ 0) :
    EqualOrder X x y ↔ ord x = ord y := by
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    have he := congrArg (fun f : Polynomial k => ord f) h
    simpa only [ord,rootMultiplicity_mul (mul_ne_zero (unit_ne hu) hx),
      rootMultiplicity_mul (mul_ne_zero (unit_ne hv) hy),ord_unit hu,ord_unit hv,zero_add] using he
  · intro h
    obtain ⟨u,hu,hu'⟩ := x.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hx 0
    obtain ⟨v,hv,hv'⟩ := y.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hy 0
    simp only [map_zero,sub_zero] at hu hu' hv hv'
    refine ⟨v,u,(Polynomial.irreducible_X (R := k)).coprime_iff_not_dvd.mpr hv',
      (Polynomial.irreducible_X (R := k)).coprime_iff_not_dvd.mpr hu',?_⟩
    conv_lhs => rw [hu]
    conv_rhs => rw [hv]
    change v*(X ^ ord x * u) = u*(X ^ ord y * v)
    rw [h]
    ring

section Syntax
open MvPolynomial
variable {β : Type} {R : Type} [CommRing R]

def equalOrderFormula (t x y : Term β) : EFormula β :=
  let w (j : Fin 6) : Term (β ⊕ Fin 6) := MvPolynomial.X (.inr j)
  let l := MvPolynomial.rename (Sum.inl (β := Fin 6))
  ((EFormula.atom (w 2 * l t + w 3 * w 0) 1).conj
    ((EFormula.atom (w 4 * l t + w 5 * w 1) 1).conj
    (EFormula.atom (w 0*l x) (w 1*l y)))).quantify

theorem equalOrderFormula_iff (t x y : Term β) (v : β → R) :
    (equalOrderFormula t x y).Realize v ↔ EqualOrder
      (eval₂Hom (Int.castRingHom R) v t) (eval₂Hom (Int.castRingHom R) v x) (eval₂Hom (Int.castRingHom R) v y) := by
  simp only [equalOrderFormula,EFormula.realize_quantify,EFormula.realize_conj,EFormula.realize_atom,
    map_add,map_mul,map_one,eval₂Hom_X',Sum.elim_inr,eval₂Hom_rename,Function.comp_def,Sum.elim_inl]
  constructor
  · rintro ⟨w,h0,h1,h2⟩
    exact ⟨w 0,w 1,⟨w 2,w 3,h0⟩,⟨w 4,w 5,h1⟩,h2⟩
  · rintro ⟨u,w,⟨a,b,hu⟩,⟨c,d,hw⟩,he⟩
    exact ⟨![u,w,a,b,c,d],hu,hw,he⟩

/-- Uniformity needed from PPV's symmetric Frobenius formula. Variables are
the two function arguments followed by the named indeterminate. -/
def PolynomialFrobenius (p : ℕ) (B : EFormula (Fin 3)) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K p] (x y : Polynomial K), x ≠ 0 → y ≠ 0 →
    (B.Realize ![x,y,Polynomial.X] ↔ (∃ j : ℕ, y=x^(p^j)) ∨ (∃ j : ℕ, x=y^(p^j)))

def dividesFormula (B : EFormula (Fin 3)) (t x y : Term β) : EFormula β :=
  let a : Term (β ⊕ Fin 2) := MvPolynomial.X (.inr 0)
  let b : Term (β ⊕ Fin 2) := MvPolynomial.X (.inr 1)
  let l := MvPolynomial.rename (Sum.inl (β := Fin 2))
  ((EFormula.neAtom a 0).conj ((EFormula.neAtom b 0).conj
    ((B.call ![a,b,l t]).conj ((equalOrderFormula (l t) a (l x)).conj
      (equalOrderFormula (l t) b (l y)))))).quantify

theorem dividesFormula_iff (B : EFormula (Fin 3)) (t x y : Term β) (v : β → R) :
    (dividesFormula B t x y).Realize v ↔
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ B.Realize ![a,b,eval₂Hom (Int.castRingHom R) v t] ∧
      EqualOrder (eval₂Hom (Int.castRingHom R) v t) a (eval₂Hom (Int.castRingHom R) v x) ∧
      EqualOrder (eval₂Hom (Int.castRingHom R) v t) b (eval₂Hom (Int.castRingHom R) v y) := by
  let ev (f : Term β) := eval₂Hom (Int.castRingHom R) v f
  have vec (w : Fin 2 → R) :
      (fun j => eval₂Hom (Int.castRingHom R) (Sum.elim v w)
        (![MvPolynomial.X (.inr 0),MvPolynomial.X (.inr 1),MvPolynomial.rename Sum.inl t] j)) = ![w 0,w 1,ev t] := by
    funext j
    fin_cases j <;> simp [ev,eval₂Hom_rename,Function.comp_def]
  simp only [dividesFormula,EFormula.realize_quantify,EFormula.realize_conj,EFormula.realize_neAtom,
    EFormula.realize_call,vec,equalOrderFormula_iff,eval₂Hom_X',map_zero,Sum.elim_inr,
    eval₂Hom_rename,Function.comp_def,Sum.elim_inl]
  constructor
  · rintro ⟨w,hz,hn,hB,ha,hb⟩
    exact ⟨w 0,w 1,hz,hn,hB,ha,hb⟩
  · rintro ⟨a,b,hz,hn,hB,ha,hb⟩
    exact ⟨![a,b],hz,hn,hB,ha,hb⟩

theorem dividesFormula_ord {p : ℕ} [Fact p.Prime] [Finite k] [CharP k p] (B : EFormula (Fin 3))
    (hB : PolynomialFrobenius p B) (t x y : Term β) (v : β → Polynomial k)
    (ht : eval₂Hom (Int.castRingHom (Polynomial k)) v t = Polynomial.X)
    (hx : eval₂Hom (Int.castRingHom (Polynomial k)) v x ≠ 0)
    (hy : eval₂Hom (Int.castRingHom (Polynomial k)) v y ≠ 0) :
    (dividesFormula B t x y).Realize v ↔ PDiv p
      (ord (eval₂Hom (Int.castRingHom (Polynomial k)) v x)) (ord (eval₂Hom (Int.castRingHom (Polynomial k)) v y)) := by
  let a := eval₂Hom (Int.castRingHom (Polynomial k)) v x
  let b := eval₂Hom (Int.castRingHom (Polynomial k)) v y
  rw [dividesFormula_iff,ht]
  constructor
  · rintro ⟨a',b',ha',hb',h,he,hf⟩
    have he' := (equalOrder_iff ha' hx).mp he
    have hf' := (equalOrder_iff hb' hy).mp hf
    rcases (hB k a' b' ha' hb').mp h with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨j,by rw [←hf',←he',hj,ord_pow ha']⟩
    · exact Or.inr ⟨j,by rw [←hf',←he',hj,ord_pow hb']⟩
  · intro h
    let a' : Polynomial k := Polynomial.X ^ ord a
    let b' : Polynomial k := Polynomial.X ^ ord b
    have ha' : a' ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hb' : b' ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    refine ⟨a',b',ha',hb',(hB k _ _ ha' hb').mpr ?_,
      (equalOrder_iff ha' hx).mpr (ord_X_pow _),(equalOrder_iff hb' hy).mpr (ord_X_pow _)⟩
    rcases h with ⟨j,hj⟩|⟨j,hj⟩
    · exact Or.inl ⟨j,by change Polynomial.X ^ ord b = (Polynomial.X ^ ord a : Polynomial k)^(p^j); rw [←pow_mul,hj]⟩
    · exact Or.inr ⟨j,by change Polynomial.X ^ ord a = (Polynomial.X ^ ord b : Polynomial k)^(p^j); rw [←pow_mul,hj]⟩

end Syntax

/-! Translation of every positive-existential arithmetic formula using the
same X-adic valuation for all its free and bound variables. -/
section Translation
open MvPolynomial

private def term {α β : Type} (t : Term β) (v : α → Term β) : AddTerm α → Term β
  | .var j => v j
  | .zero => 1
  | .one => t
  | .add a b => term t v a * term t v b

private theorem term_ord {α β : Type} (t : Term β) (v : α → Term β) (x : β → Polynomial k)
    (n : α → ℕ) (ht : eval₂Hom (Int.castRingHom (Polynomial k)) x t = Polynomial.X)
    (hv : ∀ i, eval₂Hom (Int.castRingHom (Polynomial k)) x (v i) ≠ 0)
    (hn : ∀ i, ord (eval₂Hom (Int.castRingHom (Polynomial k)) x (v i)) = n i) (a : AddTerm α) :
    eval₂Hom (Int.castRingHom (Polynomial k)) x (term t v a) ≠ 0 ∧
    ord (eval₂Hom (Int.castRingHom (Polynomial k)) x (term t v a)) = a.eval n := by
  induction a with
  | var j => exact ⟨hv j,hn j⟩
  | zero => simp [term,AddTerm.eval,ord]
  | one =>
    simp only [term,ht,AddTerm.eval]
    exact ⟨Polynomial.X_ne_zero,by simpa using ord_X_pow (k := k) 1⟩
  | add a b ha hb =>
    simp only [term,map_mul,AddTerm.eval]
    exact ⟨mul_ne_zero ha.1 hb.1,(rootMultiplicity_mul (mul_ne_zero ha.1 hb.1)).trans (congrArg₂ (·+·) ha.2 hb.2)⟩

private def matrix {α β : Type} (B : EFormula (Fin 3)) (t : Term β) (v : α → Term β) :
    PositiveMatrix α → EFormula β
  | .eqn a b => equalOrderFormula t (term t v a) (term t v b)
  | .pdiv a b => dividesFormula B t (term t v a) (term t v b)
  | .conj f g => (matrix B t v f).conj (matrix B t v g)
  | .disj f g => (matrix B t v f).disj (matrix B t v g)

private theorem matrix_ord {α β : Type} {p : ℕ} [Fact p.Prime] [Finite k] [CharP k p]
    (B : EFormula (Fin 3)) (hB : PolynomialFrobenius p B) (t : Term β) (v : α → Term β) (x : β → Polynomial k)
    (n : α → ℕ) (ht : eval₂Hom (Int.castRingHom (Polynomial k)) x t = Polynomial.X)
    (hv : ∀ i, eval₂Hom (Int.castRingHom (Polynomial k)) x (v i) ≠ 0)
    (hn : ∀ i, ord (eval₂Hom (Int.castRingHom (Polynomial k)) x (v i)) = n i) (m : PositiveMatrix α) :
    (matrix B t v m).Realize x ↔ m.Realize p n := by
  have h := term_ord t v x n ht hv hn
  induction m with
  | eqn a b =>
    rw [matrix,equalOrderFormula_iff,ht,equalOrder_iff (h a).1 (h b).1,(h a).2,(h b).2]
    rfl
  | pdiv a b =>
    rw [matrix,dividesFormula_ord B hB _ _ _ _ ht (h a).1 (h b).1,(h a).2,(h b).2]
    rfl
  | conj f g hf hg => exact (EFormula.realize_conj ..).trans (and_congr hf hg)
  | disj f g hf hg => exact (EFormula.realize_disj ..).trans (or_congr hf hg)

private def guardAll {α : Type} (m : ℕ) (v : Fin m → Term α) : EFormula α :=
  (List.ofFn (fun i => EFormula.neAtom (v i) 0)).foldr EFormula.conj (EFormula.atom 0 0)

private theorem guardAll_iff {α : Type} {R : Type} [CommRing R] (m : ℕ) (v : Fin m → Term α) (x : α → R) :
    (guardAll m v).Realize x ↔ ∀ j, eval₂Hom (Int.castRingHom R) x (v j) ≠ 0 := by
  have hh (l : List (Fin m)) :
      ((l.map (fun i => EFormula.neAtom (v i) 0)).foldr EFormula.conj (EFormula.atom 0 0)).Realize x ↔
        ∀ j∈l, eval₂Hom (Int.castRingHom R) x (v j) ≠ 0 := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  simpa [guardAll,List.map_ofFn] using hh (List.ofFn id)

private def addresses {n m : ℕ} : Fin n ⊕ Fin m → Term ((Fin n ⊕ Fin 1) ⊕ Fin m) :=
  Sum.elim (fun i => MvPolynomial.X (.inl (.inl i))) (fun j => MvPolynomial.X (.inr j))

def translate {n : ℕ} (B : EFormula (Fin 3)) (θ : PositiveFormula (Fin n)) : EFormula (Fin n ⊕ Fin 1) :=
  let t : Term ((Fin n ⊕ Fin 1) ⊕ Fin θ.witnesses) := MvPolynomial.X (.inl (.inr 0))
  let w (j : Fin θ.witnesses) := addresses (n := n) (Sum.inr j)
  ((guardAll _ w).conj (matrix B t addresses θ.matrix)).quantify

theorem translate_iff {p n : ℕ} [Fact p.Prime] [Finite k] [CharP k p]
    (B : EFormula (Fin 3)) (hB : PolynomialFrobenius p B) (θ : PositiveFormula (Fin n))
    (x : Fin n → Polynomial k) (hx : ∀ j, x j ≠ 0) :
    (translate B θ).Realize (Sum.elim x (fun _ => Polynomial.X)) ↔ θ.Realize p (ord ∘ x) := by
  let t : Term ((Fin n ⊕ Fin 1) ⊕ Fin θ.witnesses) := MvPolynomial.X (.inl (.inr 0))
  let v (w : Fin θ.witnesses → Polynomial k) := Sum.elim (Sum.elim x (fun _ : Fin 1 => Polynomial.X)) w
  have hs (w : Fin θ.witnesses → Polynomial k) (i : Fin n ⊕ Fin θ.witnesses) :
      eval₂Hom (Int.castRingHom (Polynomial k)) (v w) (addresses i) = Sum.elim x w i := by
    cases i <;> simp [v,addresses]
  have hm (w : Fin θ.witnesses → Polynomial k) (hw : ∀ j, w j ≠ 0) :
      (matrix B t addresses θ.matrix).Realize (v w) ↔ θ.matrix.Realize p (Sum.elim (ord ∘ x) (ord ∘ w)) := by
    apply matrix_ord B hB
    · simp [t,v]
    · intro i
      rw [hs]
      cases i with
      | inl j => exact hx j
      | inr j => exact hw j
    · intro i
      rw [hs]
      cases i <;> rfl
  simp only [translate,EFormula.realize_quantify,EFormula.realize_conj,guardAll_iff,addresses,Sum.elim_inr,eval₂Hom_X']
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨ord ∘ w,(hm w hw).mp h⟩
  · rintro ⟨a,ha⟩
    let w (j : Fin θ.witnesses) : Polynomial k := Polynomial.X^(a j)
    have hw j : w j ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have he : ord ∘ w = a := funext (fun j => ord_X_pow _)
    exact ⟨w,hw,(hm w hw).mpr (by rwa [he])⟩

end Translation

end
end Fpt.PPV.PolynomialRing
