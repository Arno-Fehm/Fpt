import Fpt.Section02.CertificateCodes
import Fpt.Section02.CertificateConstruction
import Fpt.Section02.CertificateEnumeration
import Fpt.Section02.Encoding
import Fpt.Section02.ArithmeticModel

/-! Section 2.7. A single existential tuple supplies polynomial code
representatives, their evaluations, and the coefficient-field generator for
all rational expressions simultaneously. -/
namespace Fpt.CoefficientFormula
open MvPolynomial
noncomputable section

abbrev Arity (n : ℕ) := 3+n+n
abbrev Free (n : ℕ) := Fin 1 ⊕ Fin n
abbrev Witness (n : ℕ) := (Fin (Arity n) ⊕ Fin (Arity n)) ⊕ Unit
abbrev basic := CoefficientCertificates.headerIndex
abbrev numerator {n : ℕ} (i : Fin n) := CoefficientCertificates.numIndex i
abbrev denominator {n : ℕ} (i : Fin n) := CoefficientCertificates.denomIndex i

private def quantifyType {α β : Type} [Fintype β] (f : EFormula (α ⊕ β)) : EFormula α :=
  (f.call (fun i => X (Sum.map id (Fintype.equivFin β) i))).quantify

private theorem realize_quantifyType {α β K : Type} [Fintype β] [CommRing K]
    (f : EFormula (α ⊕ β)) (v : α → K) :
    (quantifyType f).Realize v ↔ ∃ w : β → K, f.Realize (Sum.elim v w) := by
  rw [quantifyType,EFormula.realize_quantify]
  simp only [EFormula.realize_call,eval₂Hom_X']
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w ∘ Fintype.equivFin β,?_⟩
    convert hw using 2
    rename_i i
    cases i <;> rfl
  · rintro ⟨w,hw⟩
    refine ⟨w ∘ (Fintype.equivFin β).symm,?_⟩
    convert hw using 2
    rename_i i
    cases i <;> simp [Function.comp_def]

private theorem realize_snoc_call {n : ℕ} {α K : Type} [CommRing K]
    (f : EFormula (Fin (n+1))) (z : Fin n → Term α) (u : Term α) (v : α → K) :
    (f.call (Fin.snoc z u)).Realize v ↔ f.Realize
      (Fin.snoc (fun j => eval₂Hom (Int.castRingHom K) v (z j)) (eval₂Hom (Int.castRingHom K) v u)) := by
  rw [EFormula.realize_call]
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

/-- The cleared Artin–Schreier equation with a nonzero denominator. -/
def asTest {α : Type} (p : ℕ) (a d : Term α) : EFormula α :=
  let a' : Term (α ⊕ Fin 1) := rename Sum.inl a
  let d' : Term (α ⊕ Fin 1) := rename Sum.inl d
  let w : Term (α ⊕ Fin 1) := X (.inr 0)
  (EFormula.neAtom d 0).conj (EFormula.atom a' (d'*(w^p-w))).quantify

theorem asTest_realize {α K : Type} [Field K] (p : ℕ) (a d : Term α) (v : α → K) :
    (asTest p a d).Realize v ↔
      let ev := eval₂Hom (Int.castRingHom K) v
      ev d ≠ 0 ∧ ∃ w : K, ev a = ev d*(w^p-w) := by
  dsimp only
  simp only [asTest,EFormula.realize_conj,EFormula.realize_neAtom,EFormula.realize_quantify,
    EFormula.realize_atom]
  simp [Fin.exists_fin_succ_pi,eval₂Hom_rename,eval₂_rename,Function.comp_def]

private def body (p Q n : ℕ) (C : EFormula (Fin 1)) (E : EFormula (Fin 3))
    (A : EFormula (Fin (Arity n+1))) : EFormula (Free n ⊕ Witness n) :=
  let u : Term (Free n ⊕ Witness n) := X (.inl (.inl 0))
  let z (i : Fin n) : Term (Free n ⊕ Witness n) := X (.inl (.inr i))
  let code (i : Fin (Arity n)) : Term (Free n ⊕ Witness n) := X (.inr (.inl (.inl i)))
  let val (i : Fin (Arity n)) : Term (Free n ⊕ Witness n) := X (.inr (.inl (.inr i)))
  let b : Term (Free n ⊕ Witness n) := X (.inr (.inr ()))
  let d := u^Q-u-b
  let genTest := asTest p (val (basic n 1)-d*(b*val (basic n 2))) d
  let tests := Arithmetic.allFin n (fun i =>
    asTest p (z i*val (denominator i)-b*val (numerator i)) (val (denominator i)))
  (C.call ![b]).conj ((A.call (Fin.snoc code u)).conj
    ((Arithmetic.allFin (Arity n) (fun j => E.call ![code j,val j,u])).conj (genTest.conj tests)))

def formula (p Q n : ℕ) (C : EFormula (Fin 1)) (E : EFormula (Fin 3))
    (A : EFormula (Fin (Arity n+1))) : EFormula (Free n) := quantifyType (body p Q n C E A)

def TestValues {K : Type} [Field K] (p Q n : ℕ) (u : K) (z : Fin n → K) (b : K)
    (w : Fin (Arity n) → K) : Prop :=
    (g Q u-b ≠ 0 ∧ ∃ y : K, w (basic n 1)-(g Q u-b)*(b*w (basic n 2)) = (g Q u-b)*(y^p-y)) ∧
      ∀ i, w (denominator i) ≠ 0 ∧ ∃ y : K,
        z i*w (denominator i)-b*w (numerator i) = w (denominator i)*(y^p-y)

theorem formula_realize {p Q n : ℕ} {C : EFormula (Fin 1)} {E : EFormula (Fin 3)}
    {A : EFormula (Fin (Arity n+1))} {K : Type} [Field K] (u : K) (z : Fin n → K) :
    (formula p Q n C E A).Realize (Sum.elim ![u] z) ↔
      ∃ (b : K) (cs vs : Fin (Arity n) → K), C.Realize ![b] ∧ A.Realize (Fin.snoc cs u) ∧
        (∀ j, E.Realize ![cs j,vs j,u]) ∧ TestValues p Q n u z b vs := by
  let V := Sum.elim ![u] z
  have h (w : Witness n → K) : (body p Q n C E A).Realize (Sum.elim V w) ↔
      C.Realize ![w (.inr ())] ∧ A.Realize (Fin.snoc (fun j => w (.inl (.inl j))) u) ∧
      (∀ j, E.Realize ![w (.inl (.inl j)),w (.inl (.inr j)),u]) ∧
      TestValues p Q n u z (w (.inr ())) (fun j => w (.inl (.inr j))) := by
    unfold body
    simp only [EFormula.realize_conj,realize_single,realize_triple,realize_snoc_call,
      Arithmetic.realize_allFin,asTest_realize]
    simp [V,TestValues,g]
  rw [formula,realize_quantifyType]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,_,_,(h w).mp hw⟩
  · rintro ⟨b,cs,vs,hw⟩
    exact ⟨Sum.elim (Sum.elim cs vs) (fun _ => b), (h _).mpr hw⟩

theorem testValues_iff {p Q n : ℕ} {K : Type} [Field K] {u b : K}
    {z : Fin n → K} {w : Fin (Arity n) → K} :
    TestValues p Q n u z b w ↔
      (g Q u-b ≠ 0 ∧ asEquivalent p (w (basic n 1)/(g Q u-b)) (b*w (basic n 2))) ∧
      ∀ i, w (denominator i) ≠ 0 ∧ asEquivalent p (z i) (b*w (numerator i)/w (denominator i)) := by
  constructor
  · rintro ⟨⟨hd,y,hy⟩,h⟩
    constructor
    · refine ⟨hd,y,?_⟩
      field_simp [hd]
      linear_combination hy
    · intro i
      obtain ⟨hd,y,hy⟩ := h i
      refine ⟨hd,y,?_⟩
      field_simp [hd]
      linear_combination hy
  · rintro ⟨⟨hd,y,hy⟩,h⟩
    constructor
    · refine ⟨hd,y,?_⟩
      field_simp [hd] at hy
      linear_combination hy
    · intro i
      obtain ⟨hd,y,hy⟩ := h i
      refine ⟨hd,y,?_⟩
      field_simp [hd] at hy
      linear_combination hy

/-- The correctness property for a fixed finite family of rational
expressions. One polynomial P works in every component. -/
structure DefinesClasses {p n : ℕ} [Fact p.Prime] (r : Fin n → RationalExpression p)
    (Ψ : EFormula (Free n)) (k : Type) [Field k] [CharP k p] : Prop where
  nonconstant : ∀ (u : RatFunc k) (z : Fin n → RatFunc k), ¬IsConstant u →
    (Ψ.Realize (Sum.elim ![u] z) ↔ ∃ P : Polynomial k, ∀ i, (r i).Defined u (Polynomial.aeval u P) ∧
        asEquivalent p (z i) ((r i).value u (Polynomial.aeval u P)))
  constant : ∀ (u : RatFunc k) (z : Fin n → RatFunc k), IsConstant u →
    Ψ.Realize (Sum.elim ![u] z) → ∀ i, ∃ c : k, asEquivalent p (z i) (RatFunc.C c)

theorem constant_classes {p Q n : ℕ} {C : EFormula (Fin 1)} {E : EFormula (Fin 3)}
    {A : EFormula (Fin (Arity n+1))} {k : Type} [Field k] [Finite k] [CharP k p]
    (hC : DefinesConstants p C) (hE : ∀ (c x u : RatFunc k), IsConstant u → E.Realize ![c,x,u] → IsConstant x)
    {u : RatFunc k} {z : Fin n → RatFunc k} (hu : IsConstant u)
    (h : (formula p Q n C E A).Realize (Sum.elim ![u] z)) (i : Fin n) :
    ∃ c : k, asEquivalent p (z i) (RatFunc.C c) := by
  obtain ⟨b,cs,vs,hb,_,hv,ht⟩ := (formula_realize ..).mp h
  obtain ⟨a,ha⟩ := (hC k b).mp hb
  obtain ⟨c,hc⟩ := hE _ _ _ hu (hv (numerator i))
  obtain ⟨d,hd⟩ := hE _ _ _ hu (hv (denominator i))
  have hAS := ((testValues_iff.mp ht).2 i).2
  exact ⟨a*c/d,by simpa [ha,hc,hd] using hAS⟩

section Correctness
open CoefficientCertificates
variable {p ℓ Q n : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}
variable {r : Fin n → RationalExpression p} {E : EFormula (Fin 3)}
variable {θ : PPV.PositiveFormula (Fin (Arity n))} {k : Type} [Field k] [Finite k] [CharP k p]

theorem nonconstant_sound (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25 ≤ Q)
    (hF : IsDirectedFrob p F) (hθ : ∀ v, θ.Realize p v ↔ validCodes p Q r v)
    (hE : ∀ {u : RatFunc k} {d : ℕ} {P : Place k}, ¬IsConstant u → Arithmetic.Marked p Q u d P →
      ∀ {c x : RatFunc k}, E.Realize ![c,x,u] → ∃ f : Polynomial (ZMod p),
        P.val c = P.val (g Q u)^(Encoding.code f) ∧ x = primeEval u f)
    {u : RatFunc k} (hu : ¬IsConstant u) (z : Fin n → RatFunc k)
    (hf : (formula p Q n (constantsFormula p F) E (Arithmetic.interpreted p ℓ Q Φ F θ)).Realize
      (Sum.elim ![u] z)) : ∃ f : Polynomial k, ∀ i, (r i).Defined u (Polynomial.aeval u f) ∧
        asEquivalent p (z i) ((r i).value u (Polynomial.aeval u f)) := by
  obtain ⟨b,cs,vs,hb,hA,hEv,ht⟩ := (formula_realize ..).mp hf
  obtain ⟨b,rfl⟩ := (definesConstants_of_directed hF k b).mp hb
  obtain ⟨d,P,mark⟩ := Arithmetic.exists_marked hu hQp (by omega)
  let v : Fin (Arity n+1) → RatFunc k := Fin.snoc cs u
  have hu' : ¬IsConstant (v (Fin.last (Arity n))) := by simpa [v] using hu
  have mark' : Arithmetic.Marked p Q (v (Fin.last (Arity n))) d P := by simpa [v] using mark
  obtain ⟨a,ha,hta⟩ := Arithmetic.interpreted_sound hΦ hQp hQ hF θ v hu' mark' hA
  simp only [v,Fin.snoc_castSucc,Fin.snoc_last] at ha
  have hvalues (j : Fin (Arity n)) : vs j = primeEval u (Encoding.decode p (a j)) := by
    obtain ⟨f,hv,he⟩ := hE hu mark (hEv j)
    have hfa := mark.injective (hv.symm.trans (ha j))
    rw [← hfa,Encoding.decode_code,he]
  let o := outputOfCodes p n a
  have hv : Valid Q r o := (hθ a).mp hta
  obtain ⟨hgen,hv'⟩ := testValues_iff.mp ht
  have hAS : asEquivalent p (primeEval u o.S / (g Q u-RatFunc.C b)) (RatFunc.C b*primeEval u o.H) := by
    simpa only [hvalues,o,outputOfCodes,basic] using hgen.2
  apply valid_sound hQp (by omega) hv hu b z hAS
  intro i
  simpa only [hvalues,o,outputOfCodes,numerator,denominator] using (hv' i).2

theorem nonconstant_complete (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25 ≤ Q)
    (hF : IsDirectedFrob p F) (hθ : ∀ v, θ.Realize p v ↔ validCodes p Q r v)
    (hE : ∀ {u : RatFunc k}, ¬IsConstant u → ∀ f : Polynomial (ZMod p),
      E.Realize ![(g Q u)^(Encoding.code f),primeEval u f,u])
    {u : RatFunc k} (hu : ¬IsConstant u) (z : Fin n → RatFunc k) (f : Polynomial k)
    (hf : ∀ i, (r i).Defined u (Polynomial.aeval u f) ∧
        asEquivalent p (z i) ((r i).value u (Polynomial.aeval u f))) :
    (formula p Q n (constantsFormula p F) E (Arithmetic.interpreted p ℓ Q Φ F θ)).Realize
      (Sum.elim ![u] z) := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  obtain ⟨o,b,hv,hgen,hAS,hr⟩ := exists_valid_at (by omega : 1<Q) r hu f (fun i => (hf i).1)
  apply (formula_realize ..).mpr
  let vs := fun j => primeEval u (o.toTuple j)
  let cs := fun j => (g Q u)^(o.toCodes j)
  have ht : θ.Realize p o.toCodes := (hθ _).mpr (by simpa [validCodes] using hv)
  refine ⟨RatFunc.C b,cs,vs,(definesConstants_of_directed hF k _).mpr ⟨b,rfl⟩,
    Arithmetic.interpreted_complete hΦ hQp (by omega) hF θ u hu _ ht,
    fun j => by simpa only [cs,vs,Output.toCodes,Function.comp_apply] using hE hu (o.toTuple j),
    testValues_iff.mpr ⟨⟨sub_ne_zero.mpr hgen,?_⟩,?_⟩⟩
  · simpa [vs,basic,headerIndex,Output.toTuple] using hAS
  · intro i
    obtain ⟨hd,he⟩ := hr i
    simpa [vs,numerator,denominator,numIndex,denomIndex,Output.toTuple] using
      And.intro hd (asEquivalent_trans (hf i).2 he)

/-- Uniformity in the finite constant field is retained at the syntax level.
The three evaluation properties are precisely the outputs of Section 2.6. -/
theorem definesClasses (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25 ≤ Q)
    (hF : IsDirectedFrob p F) (hθ : ∀ v, θ.Realize p v ↔ validCodes p Q r v)
    (hs : ∀ {u : RatFunc k} {d : ℕ} {P : Place k}, ¬IsConstant u → Arithmetic.Marked p Q u d P →
      ∀ {c x : RatFunc k}, E.Realize ![c,x,u] → ∃ f : Polynomial (ZMod p),
        P.val c = P.val (g Q u)^(Encoding.code f) ∧ x = primeEval u f)
    (hc : ∀ {u : RatFunc k}, ¬IsConstant u → ∀ f : Polynomial (ZMod p),
      E.Realize ![(g Q u)^(Encoding.code f),primeEval u f,u])
    (hk : ∀ (c x u : RatFunc k), IsConstant u → E.Realize ![c,x,u] → IsConstant x) :
    DefinesClasses r (formula p Q n (constantsFormula p F) E (Arithmetic.interpreted p ℓ Q Φ F θ)) k where
  nonconstant _ z hu := ⟨nonconstant_sound hΦ hQp hQ hF hθ hs hu z,
    fun ⟨f,hf⟩ => nonconstant_complete hΦ hQp hQ hF hθ hc hu z f hf⟩
  constant _ _ hu h := constant_classes (definesConstants_of_directed hF) hk hu h

end Correctness

/-- The three parts of the evaluation theorem used in the coefficient construction. -/
structure EvaluatesCodes (p Q : ℕ) [Fact p.Prime] (E : EFormula (Fin 3)) : Prop where
  sound : ∀ (k : Type) [Field k] [Finite k] [CharP k p]
    {u : RatFunc k} {d : ℕ} {P : Place k}, ¬IsConstant u → Arithmetic.Marked p Q u d P →
      ∀ {c x : RatFunc k}, E.Realize ![c,x,u] → ∃ f : Polynomial (ZMod p),
        P.val c = P.val (g Q u)^(Encoding.code f) ∧ x = primeEval u f
  complete : ∀ (k : Type) [Field k] [Finite k] [CharP k p]
    {u : RatFunc k}, ¬IsConstant u → ∀ f : Polynomial (ZMod p),
      E.Realize ![(g Q u)^(Encoding.code f),primeEval u f,u]
  constant : ∀ (k : Type) [Field k] [Finite k] [CharP k p]
    (c x u : RatFunc k), IsConstant u → E.Realize ![c,x,u] → IsConstant x

/-- Lemma 2.29. The field-independent formula uses the existential arithmetic
formula for certificate validity and the evaluation formula of Section 2.6. -/
theorem exists_definesClasses {p ℓ Q n : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula}
    {F E : EFormula (Fin 3)} (r : Fin n → RationalExpression p)
    (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25 ≤ Q)
    (hF : IsDirectedFrob p F) (hE : EvaluatesCodes p Q E) :
    ∃ Ψ : EFormula (Free n), ∀ (k : Type) [Field k] [Finite k] [CharP k p],
      DefinesClasses r Ψ k := by
  obtain ⟨θ,hθ⟩ := CoefficientCertificates.validCodes_positive Q r
  refine ⟨formula p Q n (constantsFormula p F) E (Arithmetic.interpreted p ℓ Q Φ F θ),?_⟩
  intro k _ _ _
  exact definesClasses hΦ hQp hQ hF (hθ p hp.out.one_lt) (hE.sound k) (hE.complete k) (hE.constant k)

end
end Fpt.CoefficientFormula
