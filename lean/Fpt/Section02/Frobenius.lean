import Fpt.References.Daans
import Fpt.Section02.FrobGeometry
import Fpt.Section01.Statements
import Fpt.FormulaOperations
import Fpt.References.DDF
import Mathlib.Tactic.FinCases

/-! Section 2.1. The ternary formula is in the order (a,b,u), where u is the
parameter. Its behavior at constant parameters is stated separately. -/
namespace Fpt
open Polynomial
noncomputable section

structure IsDirectedFrob (p : ℕ) (F : EFormula (Fin 3)) : Prop where
  nonconstant : ∀ (k : Type) [Field k] [Finite k] [CharP k p] (a b u : RatFunc k),
    ¬ IsConstant u → (F.Realize ![a,b,u] ↔ FrobOrbit p a b)
  constant : ∀ (k : Type) [Field k] [Finite k] [CharP k p] (a b u : RatFunc k),
    IsConstant u → F.Realize ![a,b,u] → (IsConstant a ↔ IsConstant b)

def DefinesConstants (p : ℕ) (C : EFormula (Fin 1)) : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (x : RatFunc k),
    C.Realize ![x] ↔ IsConstant x

theorem constant_sub {k : Type*} [Field k] {a b : RatFunc k}
    (ha : IsConstant a) (hb : IsConstant b) : IsConstant (a-b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a-b, (map_sub _ _ _).symm⟩

theorem isConstant_iff_frobCycle {p : ℕ} [hp : Fact p.Prime] {k : Type*}
    [Field k] [Finite k] [CharP k p] (x : RatFunc k) :
    IsConstant x ↔ FrobOrbit p (x^p) x := by
  constructor
  · rintro ⟨a, rfl⟩
    let : Fintype k := Fintype.ofFinite k
    obtain ⟨d, _, hd⟩ := FiniteField.card k p
    refine ⟨d.val - 1, ?_⟩
    have hd1 : d.val - 1 + 1 = d.val := Nat.sub_add_cancel (show 1 ≤ d.val from d.property)
    rw [← pow_mul, ← pow_succ', hd1, ← hd, ← map_pow, FiniteField.pow_card]
  · rintro ⟨j, h⟩
    by_contra hnc
    apply transcendental_of_nonconstant hnc
    refine ⟨X^(p^(j+1)) - X, FiniteField.X_pow_card_pow_sub_X_ne_zero k (by omega) hp.out.one_lt, ?_⟩
    simpa [pow_succ', pow_mul] using sub_eq_zero.mpr h.symm

/-- Construct the constant predicate, using two parameters so at least one is
nonconstant for every nonconstant input. -/
def constantsFormula (p : ℕ) (F : EFormula (Fin 3)) : EFormula (Fin 1) :=
  let z : Term (Fin 1 ⊕ Fin 1) := MvPolynomial.X (.inl 0)
  let u : Term (Fin 1 ⊕ Fin 1) := MvPolynomial.X (.inr 0)
  ((F.call ![z^p,z,u]).conj (F.call ![z^p,z,u+z])).quantify

theorem realize_triple {R : Type*} [CommRing R] {α : Type} (F : EFormula (Fin 3))
    (a b c : Term α) (v : α → R) :
    (F.call ![a,b,c]).Realize v ↔ F.Realize ![MvPolynomial.eval₂Hom (Int.castRingHom R) v a,
        MvPolynomial.eval₂Hom (Int.castRingHom R) v b,MvPolynomial.eval₂Hom (Int.castRingHom R) v c] := by
  rw [EFormula.realize_call]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

theorem realize_single {R : Type*} [CommRing R] {α : Type} (F : EFormula (Fin 1))
    (a : Term α) (v : α → R) : (F.call ![a]).Realize v ↔
      F.Realize ![MvPolynomial.eval₂Hom (Int.castRingHom R) v a] := by
  rw [EFormula.realize_call]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i
  rfl

theorem realize_pair {R : Type*} [CommRing R] {α : Type} (F : BinaryFormula)
    (a b : Term α) (v : α → R) : (F.call ![a,b]).Realize v ↔
      F.Holds (MvPolynomial.eval₂Hom (Int.castRingHom R) v a)
        (MvPolynomial.eval₂Hom (Int.castRingHom R) v b) := by
  rw [EFormula.realize_call, BinaryFormula.Holds]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

theorem constantsFormula_realize {p : ℕ} {F : EFormula (Fin 3)} {R : Type*} [CommRing R] (z : R) :
    (constantsFormula p F).Realize ![z] ↔ ∃ u : R, F.Realize ![z^p,z,u] ∧ F.Realize ![z^p,z,u+z] := by
  unfold constantsFormula
  rw [EFormula.realize_quantify, Fin.exists_fin_succ_pi]
  simp only [EFormula.realize_conj, realize_triple, Fin.exists_fin_zero_pi]
  simp

/-- Corollary 2.4, from the two clauses in Proposition 2.3. -/
theorem definesConstants_of_directed {p : ℕ} [Fact p.Prime] {F : EFormula (Fin 3)}
    (hF : IsDirectedFrob p F) : DefinesConstants p (constantsFormula p F) := by
  intro k _ _ _ z
  rw [constantsFormula_realize]
  constructor
  · rintro ⟨u, h₁, h₂⟩
    by_contra hz
    apply hz
    apply (isConstant_iff_frobCycle z).mpr
    by_cases hu : IsConstant u
    · have hnc : ¬IsConstant (u+z) := fun h ↦ hz (by simpa using constant_sub h hu)
      exact (hF.nonconstant k _ _ _ hnc).mp h₂
    · exact (hF.nonconstant k _ _ _ hu).mp h₁
  · intro hz
    have hX : ¬IsConstant (RatFunc.X : RatFunc k) := by
      rintro ⟨c, h⟩
      have he := congrArg RatFunc.intDegree h
      simp at he
    have hXz : ¬IsConstant (RatFunc.X+z) := fun h ↦ hX (by simpa using constant_sub h hz)
    have ho := (isConstant_iff_frobCycle (p := p) z).mp hz
    exact ⟨_, (hF.nonconstant k _ _ _ hX).mpr ho, (hF.nonconstant k _ _ _ hXz).mpr ho⟩

def inverseAtom {α : Type} (s r : Term α) : EFormula α :=
  ((EFormula.atom s 0).conj (EFormula.atom r 0)).disj (EFormula.atom (s*r) 1)

theorem inverseAtom_realize {α : Type} {K : Type*} [Field K] (s r : Term α) (v : α → K) :
    (inverseAtom s r).Realize v ↔ MvPolynomial.eval₂Hom (Int.castRingHom K) v r =
      (MvPolynomial.eval₂Hom (Int.castRingHom K) v s)⁻¹ := by
  simp only [inverseAtom,EFormula.realize_disj,EFormula.realize_conj,EFormula.realize_atom,
    map_zero,map_mul,map_one]
  let a := MvPolynomial.eval₂Hom (Int.castRingHom K) v s
  let b := MvPolynomial.eval₂Hom (Int.castRingHom K) v r
  change (a=0 ∧ b=0 ∨ a*b=1) ↔ b=a⁻¹
  by_cases ha : a=0
  · simp [ha]
  · simp only [ha,false_and,false_or]
    constructor
    · intro h
      exact (eq_inv_of_mul_eq_one_right h)
    · intro h
      rw [h,mul_inv_cancel₀ ha]

def symFrobFormula (p Q : ℕ) : BinaryFormula :=
  let a : Term (Fin 2 ⊕ Fin 4) := MvPolynomial.X (.inl 0)
  let b : Term (Fin 2 ⊕ Fin 4) := MvPolynomial.X (.inl 1)
  let v : Term (Fin 2 ⊕ Fin 4) := MvPolynomial.X (.inr 0)
  let w : Term (Fin 2 ⊕ Fin 4) := MvPolynomial.X (.inr 1)
  let z : Term (Fin 2 ⊕ Fin 4) := MvPolynomial.X (.inr 2)
  let t : Term (Fin 2 ⊕ Fin 4) := MvPolynomial.X (.inr 3)
  ((inverseAtom (a^Q-a) v).conj ((inverseAtom (b^Q-b) w).conj
    ((EFormula.atom (v-w) (z^p-z)).conj (EFormula.atom (a*v-b*w) (t^p-t))))).quantify

theorem symFrobFormula_realize {p Q : ℕ} {K : Type*} [Field K] (a b : K) :
    (symFrobFormula p Q).Holds a b ↔ SymFrobTests p Q a b := by
  unfold BinaryFormula.Holds symFrobFormula
  simp only [EFormula.realize_quantify,EFormula.realize_conj,inverseAtom_realize,EFormula.realize_atom]
  simp [Fin.exists_fin_succ_pi,Fin.exists_fin_zero_pi,SymFrobTests,asEquivalent,asH0,asH1,g,div_eq_mul_inv]

def stepFormula (p ℓ Q : ℕ) (Φ : BinaryFormula) : BinaryFormula :=
  let a : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inl 0)
  let b : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inl 1)
  let z : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inr 0)
  (symFrobFormula p Q).conj
    (((EFormula.atom (z*(a^Q-a)^(epsilon p)) ((b^Q-b)^ℓ)).conj (Φ.call ![z,a])).quantify)

theorem stepFormula_realize {p ℓ Q : ℕ} {Φ : BinaryFormula} {k : Type} [Field k] (a b : RatFunc k) :
    (stepFormula p ℓ Q Φ).Holds a b ↔ DirectedStep p ℓ Q Φ a b := by
  change ((symFrobFormula p Q).conj _).Realize ![a,b] ↔ _
  rw [EFormula.realize_conj]
  change ((symFrobFormula p Q).Holds a b ∧ _) ↔ _
  rw [symFrobFormula_realize,DirectedStep]
  simp only [EFormula.realize_quantify,EFormula.realize_conj,EFormula.realize_atom,realize_pair]
  simp [Fin.exists_fin_succ_pi,g]

/-- The three simultaneous tests use one witness for the image of the
parameter. Only the predicate applied to the parameter changes when a
separating element is named. -/
def orientFormula (step symmetric : BinaryFormula) : EFormula (Fin 3) :=
  let a : Term (Fin 3 ⊕ Fin 1) := MvPolynomial.X (.inl 0)
  let b : Term (Fin 3 ⊕ Fin 1) := MvPolynomial.X (.inl 1)
  let u : Term (Fin 3 ⊕ Fin 1) := MvPolynomial.X (.inl 2)
  let w : Term (Fin 3 ⊕ Fin 1) := MvPolynomial.X (.inr 0)
  ((step.call ![u,w]).conj ((symmetric.call ![a,b]).conj
    ((symmetric.call ![u*a,w*b]).conj (symmetric.call ![u*(a+1),w*(b+1)])))).quantify

theorem orientFormula_iff {K : Type*} [Field K] (step symmetric : BinaryFormula) (a b u : K) :
    (orientFormula step symmetric).Realize ![a,b,u] ↔ ∃ w : K,
      step.Holds u w ∧ symmetric.Holds a b ∧ symmetric.Holds (u*a) (w*b) ∧
        symmetric.Holds (u*(a+1)) (w*(b+1)) := by
  unfold orientFormula
  simp only [EFormula.realize_quantify,EFormula.realize_conj,realize_pair]
  simp [Fin.exists_fin_succ_pi]

theorem orientFormula_orbit {p Q : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
    (step : BinaryFormula) (hQp : IsPower p Q) (hQ : 25≤Q)
    {u : RatFunc k} (hu : ¬IsConstant u) (hstep : ∀ w : RatFunc k, step.Holds u w ↔ FrobOrbit p u w)
    (a b : RatFunc k) :
    (orientFormula step (symFrobFormula p Q)).Realize ![a,b,u] ↔ FrobOrbit p a b := by
  rw [orientFormula_iff]
  simp only [hstep,symFrobFormula_realize]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,ha,hb,hc⟩
    exact simultaneous_tests_imply_orbit hQp hQ hu j ha hb hc
  · rintro ⟨j,rfl⟩
    refine ⟨u^(p^j),⟨j,rfl⟩,FrobOrbit.asTests Q ⟨j,rfl⟩,?_,?_⟩
    · exact FrobOrbit.asTests Q ⟨j,(mul_pow ..).symm⟩
    · exact FrobOrbit.asTests Q ⟨j,by simp [mul_pow,add_pow_char_pow]⟩

def directedFormula (p ℓ Q : ℕ) (Φ : BinaryFormula) : EFormula (Fin 3) :=
  orientFormula (stepFormula p ℓ Q Φ) (symFrobFormula p Q)

theorem directedFormula_realize {p ℓ Q : ℕ} {Φ : BinaryFormula} {k : Type} [Field k]
    (a b u : RatFunc k) :
    (directedFormula p ℓ Q Φ).Realize ![a,b,u] ↔ ∃ w : RatFunc k,
      DirectedStep p ℓ Q Φ u w ∧ SymFrobTests p Q a b ∧ SymFrobTests p Q (u*a) (w*b) ∧
        SymFrobTests p Q (u*(a+1)) (w*(b+1)) := by
  simp only [directedFormula,orientFormula_iff,stepFormula_realize,symFrobFormula_realize]

/-- Proposition 2.3. The parameter may be constant in the mixed-pair clause. -/
theorem directedFormula_correct {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula}
    (hΦ : IsPolePredicate p ℓ Φ) (hQpow : IsPower p Q) (hQ : 25 ≤ Q) :
    IsDirectedFrob p (directedFormula p ℓ Q Φ) where
  nonconstant k _ _ _ a b u hu := by
    exact orientFormula_orbit _ hQpow hQ hu (fun _ => (stepFormula_realize ..).trans
      ⟨step_implies_orbit hΦ hQpow hQ hu,step_of_orbit hΦ hu⟩) a b
  constant k _ _ _ a b u hu ht := by
    obtain ⟨w,_,ha,_,_⟩ := (directedFormula_realize ..).mp ht
    exact symFrobTests_mixed hQpow (by omega) ha

theorem exists_directedFrob {p ℓ : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula}
    (hΦ : IsPolePredicate p ℓ Φ) : ∃ F, IsDirectedFrob p F :=
  ⟨directedFormula p ℓ (p^25) Φ, directedFormula_correct hΦ ⟨25,rfl⟩ (Nat.lt_pow_self hp.out.one_lt).le⟩

theorem exists_definesConstants {p ℓ : ℕ} [Fact p.Prime] {Φ : BinaryFormula}
    (hΦ : IsPolePredicate p ℓ Φ) : ∃ C, DefinesConstants p C := by
  obtain ⟨F,hF⟩ := exists_directedFrob hΦ
  exact ⟨constantsFormula p F, definesConstants_of_directed hF⟩

/-- For a fixed constant field of order q, the concluding remark of Section
2.1 removes the parameter by requiring it to be outside that field. -/
def fixedFieldFrob (q : ℕ) (F : EFormula (Fin 3)) : BinaryFormula :=
  let a : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inl 0)
  let b : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inl 1)
  let u : Term (Fin 2 ⊕ Fin 1) := MvPolynomial.X (.inr 0)
  ((EFormula.neAtom (u^q) u).conj (F.call ![a,b,u])).quantify

theorem fixedFieldFrob_correct {p : ℕ} {F : EFormula (Fin 3)} (hF : IsDirectedFrob p F)
    {k : Type} [Field k] [Fintype k] [CharP k p] (a b : RatFunc k) :
    (fixedFieldFrob (Fintype.card k) F).Holds a b ↔ FrobOrbit p a b := by
  have hf : (fixedFieldFrob (Fintype.card k) F).Holds a b ↔
      ∃ u : RatFunc k, u^(Fintype.card k)≠u ∧ F.Realize ![a,b,u] := by
    simp only [fixedFieldFrob,BinaryFormula.Holds,EFormula.realize_quantify,EFormula.realize_conj,
      EFormula.realize_neAtom,realize_triple,Fin.exists_fin_succ_pi,Fin.exists_fin_zero_pi]
    simp
  rw [hf]
  constructor
  · rintro ⟨u,hn,h⟩
    exact (hF.nonconstant k a b u (mt (DDF.pow_card_eq_iff_constant u).mpr hn)).mp h
  · intro h
    have ht : ¬IsConstant (RatFunc.X : RatFunc k) := by
      rintro ⟨c,h⟩
      exact Polynomial.X_ne_C c (by simpa using congrArg RatFunc.num h)
    exact ⟨RatFunc.X,mt (DDF.pow_card_eq_iff_constant _).mp ht,
      (hF.nonconstant k a b _ ht).mpr h⟩

end
end Fpt
