import Fpt.References.PolynomialTower
import Fpt.Section02.RationalExpressions
import Fpt.Section02.ComputableCodes

/-! Primitive-recursive representatives for families of values in a presented
ring. Existential choices of fixed codes for constants remain computable. -/
namespace Fpt.RingPresentation
open Polynomial
noncomputable section
variable {A R V : Type} [Primcodable A] [CommRing R] [Primcodable V]

def Effective (P : RingPresentation A R) (v : V → R) : Prop :=
  ∃ f : V → A, Primrec f ∧ ∀ x, P.val (f x) = v x

namespace Effective
variable {P : RingPresentation A R} {f g : V → R}

theorem coded {c : V → A} (h : Primrec c) : P.Effective (P.val ∘ c) := ⟨_,h,fun _ => rfl⟩

theorem const (x : R) : P.Effective (fun _ : V => x) := by
  obtain ⟨a,ha⟩ := P.onto x
  exact ⟨fun _ => a, Primrec.const a, fun _ => ha⟩

theorem add (hf : P.Effective f) (hg : P.Effective g) : P.Effective (fun v => f v + g v) := by
  obtain ⟨a,ha,hea⟩ := hf
  obtain ⟨b,hb,heb⟩ := hg
  exact ⟨fun v => P.add (a v) (b v),P.add_prim.comp ha hb,fun v => by rw [P.add_val,hea,heb]⟩

theorem mul (hf : P.Effective f) (hg : P.Effective g) : P.Effective (fun v => f v * g v) := by
  obtain ⟨a,ha,hea⟩ := hf
  obtain ⟨b,hb,heb⟩ := hg
  exact ⟨fun v => P.mul (a v) (b v),P.mul_prim.comp ha hb,fun v => by rw [P.mul_val,hea,heb]⟩

theorem sub (hf : P.Effective f) (hg : P.Effective g) : P.Effective (fun v => f v - g v) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1 : R)).mul hg)

theorem pow (hf : P.Effective f) (n : ℕ) : P.Effective (fun v => f v ^ n) := by
  induction n with
  | zero => simpa using const (P := P) (V := V) (1 : R)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem equal (hf : P.Effective f) (hg : P.Effective g) : PrimrecPred (fun v => f v = g v) := by
  obtain ⟨a,ha,hea⟩ := hf
  obtain ⟨b,hb,heb⟩ := hg
  exact (P.equal_prim.comp ha hb).of_eq (fun x => by rw [hea,heb])

theorem primeEval {p : ℕ} [Fact p.Prime] [CharP R p] (a : Polynomial (ZMod p))
    (hf : P.Effective f) : P.Effective (fun v => Fpt.primeEval (f v) a) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | monomial n c =>
    simpa only [Fpt.primeEval,coe_eval₂RingHom,eval₂_monomial] using
      (const (ZMod.castHom (dvd_refl p) R c)).mul (hf.pow n)

theorem expression {p : ℕ} [Fact p.Prime] [CharP R p] (a : Polynomial (Polynomial (ZMod p)))
    (hf : P.Effective f) (hg : P.Effective g) :
    P.Effective (fun v => RationalExpression.valuePoly a (f v) (g v)) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simpa only [RationalExpression.valuePoly,eval₂_add] using ha.add hb
  | monomial n c =>
    simpa only [RationalExpression.valuePoly,eval₂_monomial] using (primeEval c hf).mul (hg.pow n)

end Effective

variable (P : RingPresentation A R)

def powerCode (a : A) : ℕ → A := Nat.rec (P.onto 1).choose (fun _ z => P.mul z a)

theorem powerCode_val (a : A) (n : ℕ) : P.val (P.powerCode a n) = (P.val a)^n := by
  induction n with
  | zero =>
    change P.val (P.onto 1).choose = (P.val a)^0
    rw [pow_zero]
    exact (P.onto 1).choose_spec
  | succ n ih =>
    change P.val (P.mul (P.powerCode a n) a) = (P.val a)^(n+1)
    rw [P.mul_val,ih,pow_succ]

theorem powerCode_prim (a : A) : Primrec (P.powerCode a) := by
  unfold powerCode
  exact Primrec.nat_rec₁ _ (P.mul_prim.comp Primrec.snd (Primrec.const a))

variable {K : Type} [Field K] [Finite K] [Primcodable K]

/-- Sparse evaluation of a variable input polynomial at a fixed presented
ring element. This also covers composition with a fixed polynomial. -/
def evaluateCode (c : K → A) (x : A) (l : PolynomialCodes.Code K) : A :=
  l.foldr (fun m a => P.add (P.mul (c m.2) (P.powerCode x m.1)) a) P.zeroCode

omit [Field K] in
theorem evaluateCode_prim (c : K → A) (x : A) : Primrec (P.evaluateCode c x) := by
  have hc : Primrec c := Primrec.dom_finite _
  apply Primrec.list_foldr (h := fun (_ : PolynomialCodes.Code K) (s : (ℕ × K) × A) =>
    P.add (P.mul (c s.1.2) (P.powerCode x s.1.1)) s.2) Primrec.id (Primrec.const P.zeroCode)
  exact P.add_prim.comp (P.mul_prim.comp (hc.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    ((P.powerCode_prim x).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd)

omit [Finite K] [Primcodable K] in
theorem evaluateCode_val (i : K →+* R) (c : K → A) (hc : ∀ a, P.val (c a) = i a)
    (x : A) (l : PolynomialCodes.Code K) :
    P.val (P.evaluateCode c x l) = (PolynomialCodes.val l).eval₂ i (P.val x) := by
  induction l with
  | nil => simp [evaluateCode]
  | cons m l ih =>
    change P.val (P.add (P.mul (c m.2) (P.powerCode x m.1)) (P.evaluateCode c x l)) = _
    rw [P.add_val,P.mul_val,hc,P.powerCode_val,ih,PolynomialCodes.val_cons,eval₂_add,eval₂_monomial]

theorem effective_decode_at {p : ℕ} [Fact p.Prime] [CharP R p] [Primcodable (ZMod p)]
    (hSparse : Primrec (Fpt.Encoding.sparse p)) {c : V → ℕ} (hc : Primrec c) (x : R) :
    P.Effective (fun v => Fpt.primeEval x (Fpt.Encoding.decode p (c v))) := by
  let coeff := fun a : ZMod p => (P.onto (ZMod.castHom (dvd_refl p) R a)).choose
  obtain ⟨xc,hx⟩ := P.onto x
  refine ⟨fun v => P.evaluateCode coeff xc (Fpt.Encoding.sparse p (c v)),
    (P.evaluateCode_prim coeff xc).comp (hSparse.comp hc),fun v => ?_⟩
  rw [P.evaluateCode_val (ZMod.castHom (dvd_refl p) R) coeff (fun a => (P.onto _).choose_spec),
      Fpt.Encoding.sparse_val,hx]
  rfl

end
end Fpt.RingPresentation
