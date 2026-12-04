import Fpt.Section02.CertificateCodes
import Fpt.References.PresentedValues
import Fpt.References.MatiyasevichRobinsonDavisPutnam

/-! Effective verification of the coefficient relation. Every quantified
object is represented by a finite polynomial code. Divisibilities are
checked by their quotient witnesses. -/
namespace Fpt.CoefficientCertificates
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem includeT_injective : Function.Injective (@includeT p) :=
  Polynomial.map_injective _ Polynomial.C_injective

private theorem primeAtX (f : Uni p) : primeEval (X : Uni p) f = f := by
  have hc : ZMod.castHom (dvd_refl p) (Uni p) = Polynomial.C := Subsingleton.elim _ _
  simp [primeEval,hc]

private theorem primeAtGen (f : Uni p) : primeEval (gen p) f = C f := by
  exact (map_primeEval (Polynomial.C : Uni p →+* Bi p) X f).symm.trans (congrArg C (primeAtX f))

private theorem primeAtOuterX (f : Uni p) : primeEval (X : Bi p) f = includeT f := by
  have h := map_primeEval (@includeT p) (X : Uni p) f
  simpa only [includeT,coe_mapRingHom,Polynomial.map_X,primeAtX] using h.symm

private theorem primeAtG (Q : ℕ) (f : Uni p) :
    primeEval (g Q (X : Bi p)) f = includeT (f.comp (g Q X)) := by
  have h := map_primeEval (@includeT p) (g Q (X : Uni p)) f
  have hc : ZMod.castHom (dvd_refl p) (Uni p) = Polynomial.C := Subsingleton.elim _ _
  simpa only [g,map_sub,map_pow,includeT,coe_mapRingHom,Polynomial.map_X,primeEval,
    coe_eval₂RingHom,hc,comp] using h.symm

private def Checks {n : ℕ} (Q : ℕ) (r : Fin n → RationalExpression p) (o : Output p n)
    (w : Fin 3 → Bi p) (t : Fin n → Fin 4 → Bi p) (e : Fin n → Fin 2 → Uni p) : Prop :=
  includeT o.S = primeEval (g Q X) o.minpoly ∧
  includeT o.S - (g Q X - gen p)*(gen p * includeT o.H + ((w 1)^p-w 1)) = C o.minpoly*w 2 ∧
  ∀ i,
    includeT (o.denom i) ≠ 0 ∧ includeT (e i 0) ≠ 0 ∧ includeT (e i 1) ≠ 0 ∧
    let A := RationalExpression.valuePoly (r i).num (X : Bi p) (w 0)
    let D := RationalExpression.valuePoly (r i).denom (X : Bi p) (w 0)
    D*(t i 0)-includeT (e i 1) = C o.minpoly*(t i 2) ∧
    (A*includeT (o.denom i) - gen p*includeT (o.num i)*D)*(includeT (e i 0))^p -
      D*includeT (o.denom i)*((t i 1)^p-t i 1*(includeT (e i 0))^(p-1)) = C o.minpoly*(t i 3)

private theorem checks_iff {n : ℕ} (Q : ℕ) (r : Fin n → RationalExpression p) (o : Output p n) :
    Valid Q r o ↔ ∃ w t e, Checks Q r o w t e := by
  classical
  have ha (f : Uni p) : includeT f ≠ 0 ↔ f ≠ 0 := map_ne_zero_iff _ includeT_injective
  constructor
  · rintro ⟨hS,P,W,⟨U,hU⟩,h⟩
    choose E hE₀ using fun i => (h i).2
    choose J hJ₀ using hE₀
    choose I hI₀ using fun i => (hJ₀ i).2.2
    choose Z hZ₀ using hI₀
    choose U₁ hU₁ using fun i => (hZ₀ i).1
    choose U₂ hU₂ using fun i => (hZ₀ i).2
    refine ⟨![P,W,U],(fun i => ![I i,Z i,U₁ i,U₂ i]),(fun i => ![E i,J i]),
      ?_,hU,fun i => ⟨ha _ |>.mpr (h i).1,ha _ |>.mpr (hJ₀ i).1,ha _ |>.mpr (hJ₀ i).2.1,hU₁ i,hU₂ i⟩⟩
    rw [hS,primeAtG]
  · rintro ⟨w,t,e,hs,hmain,h⟩
    rw [primeAtG] at hs
    refine ⟨includeT_injective hs,w 0,w 1,⟨w 2,hmain⟩,fun i => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h i
    exact ⟨(ha _).mp h₁,e i 0,e i 1,(ha _).mp h₂,(ha _).mp h₃,
      t i 0,t i 1,⟨t i 2,h₄⟩,⟨t i 3,h₅⟩⟩

private theorem finiteAll {V ι : Type} [Primcodable V] [Fintype ι] (f : ι → V → Prop)
    (hf : ∀ i, PrimrecPred (f i)) : PrimrecPred (fun v => ∀ i, f i v) := by
  classical
  have hlist (l : List ι) : PrimrecPred (fun v => ∀ i ∈ l, f i v) := by
    induction l with
    | nil => exact (PrimrecPred.of_eq ((Primrec.eq.comp (Primrec.const (0 : ℕ)) (Primrec.const 0))) (fun _ => by simp))
    | cons i l ih => exact ((hf i).and ih).of_eq (fun _ => by simp)
  exact (hlist Finset.univ.toList).of_eq (fun _ => by simp)

private abbrev BC (p : ℕ) := RingPresentation.PolyCode (PolynomialCodes.Code (ZMod p))
private abbrev Wit (p n : ℕ) := (Fin 3 → BC p) × (Fin n → Fin 4 → BC p) × (Fin n → Fin 2 → ℕ)

private theorem codes_re [Primcodable (ZMod p)] {n : ℕ} (Q : ℕ) (r : Fin n → RationalExpression p) :
    REPred (validCodes p Q r) := by
  classical
  let U := PolynomialCodes.presentation (k := ZMod p)
  let B := U.polynomial
  let V := (Fin (3+n+n) → ℕ) × Wit p n
  let out (z : V) := outputOfCodes p n z.1
  let w (z : V) (j : Fin 3) := B.val (z.2.1 j)
  let t (z : V) (i : Fin n) (j : Fin 4) := B.val (z.2.2.1 i j)
  let e (z : V) (i : Fin n) (j : Fin 2) := Encoding.decode p (z.2.2.2 i j)
  have pick {A : Type} [Primcodable A] {m : ℕ} (g : V → Fin m → A) (hg : Primrec g) (i : Fin m) :
      Primrec (fun z => g z i) := Primrec.fin_app.comp hg (Primrec.const i)
  have ew (j) : B.Effective (fun z => w z j) := RingPresentation.Effective.coded
    (pick _ (Primrec.fst.comp Primrec.snd) j)
  have et (i j) : B.Effective (fun z => t z i j) := RingPresentation.Effective.coded
    (pick _ (pick _ (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) i) j)
  have decoded {f : V → ℕ} (hf : Primrec f) (x : Bi p) :
      B.Effective (fun z => primeEval x (Encoding.decode p (f z))) :=
    B.effective_decode_at Encoding.sparse_prim hf x
  have param (j : Fin (3+n+n)) (x : Bi p) :=
    decoded (pick (fun z : V => z.1) Primrec.fst j) x
  have inc (j : Fin (3+n+n)) : B.Effective (fun z : V => includeT (Encoding.decode p (z.1 j))) := by
    simpa only [primeAtOuterX] using param j X
  have ee (i : Fin n) (j : Fin 2) : B.Effective (fun z => includeT (e z i j)) := by
    simpa only [e,primeAtOuterX] using decoded
      (pick _ (pick _ (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) i) j) X
  have M : B.Effective (fun z => C (out z).minpoly) := by
    simpa only [out, outputOfCodes,primeAtGen] using param (headerIndex n 0) (gen p)
  have S : B.Effective (fun z => includeT (out z).S) := inc (headerIndex n 1)
  have H : B.Effective (fun z => includeT (out z).H) := inc (headerIndex n 2)
  have hzero : B.Effective (fun _ : V => (0 : Bi p)) := .const _
  have hG : B.Effective (fun _ : V => g Q (X : Bi p)) := .const _
  have hB : B.Effective (fun _ : V => gen p) := .const _
  have hX : B.Effective (fun _ : V => (X : Bi p)) := .const _
  have hhead := S.equal (param (headerIndex n 0) (g Q X))
  have hgen := (S.sub ((hG.sub hB).mul ((hB.mul H).add (((ew 1).pow p).sub (ew 1))))).equal (M.mul (ew 2))
  have each (i : Fin n) := by
    let T := inc (denomIndex i)
    let N := inc (numIndex i)
    let A := RingPresentation.Effective.expression (r i).num hX (ew 0)
    let D := RingPresentation.Effective.expression (r i).denom hX (ew 0)
    let E := ee i 0
    let J := ee i 1
    let relI := ((D.mul (et i 0)).sub J).equal (M.mul (et i 2))
    let relZ := ((((A.mul T).sub ((hB.mul N).mul D)).mul (E.pow p)).sub
      ((D.mul T).mul (((et i 1).pow p).sub ((et i 1).mul (E.pow (p-1)))))).equal (M.mul (et i 3))
    exact (T.equal hzero).not.and ((E.equal hzero).not.and ((J.equal hzero).not.and (relI.and relZ)))
  have hcheck : PrimrecPred (fun z : V => Checks Q r (out z) (w z) (t z) (e z)) :=
    hhead.and (hgen.and (finiteAll _ each))
  have he := re_exists_decidable (fun v (a : Wit p n) => Checks Q r (outputOfCodes p n v)
      (fun j => B.val (a.1 j)) (fun i j => B.val (a.2.1 i j))
      (fun i j => Encoding.decode p (a.2.2 i j))) hcheck.computablePred
  apply he.of_eq
  intro v
  constructor
  · rintro ⟨a,h⟩
    exact (checks_iff ..).mpr ⟨_,_,_,h⟩
  · intro h
    obtain ⟨W,T,E,hE⟩ := (checks_iff ..).mp h
    choose w₀ hw₀ using fun j => B.onto (W j)
    choose t₀ ht₀ using fun i j => B.onto (T i j)
    refine ⟨(w₀,t₀,fun i j => Encoding.code (E i j)),?_⟩
    simpa only [hw₀,ht₀,Encoding.decode_code] using hE

/-- The numerical relation really is recursively enumerable, with arity independent of κ. -/
theorem validCodes_re {n : ℕ} (Q : ℕ) (r : Fin n → RationalExpression p) :
    REPred (validCodes p Q r) := by
  let : Primcodable (ZMod p) := Primcodable.ofEquiv _ (Fintype.equivFin (ZMod p))
  exact codes_re Q r

theorem validCodes_positive {n : ℕ} (Q : ℕ) (r : Fin n → RationalExpression p) :
    ∃ f : PPV.PositiveFormula (Fin (3+n+n)), ∀ s, 1<s → ∀ v, f.Realize s v ↔ validCodes p Q r v :=
  DPRM.positive_of_rePred (validCodes_re Q r)

end
end Fpt.CoefficientCertificates
