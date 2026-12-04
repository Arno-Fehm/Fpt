import Fpt.Language
import Mathlib.Computability.Reduce

/-! Computably enumerable sets in a concrete presentation (Pasten, Section 2).
Repeated codes for an element are allowed. Equality of represented elements
is tested on codes, which is important for fractions of polynomials. -/

namespace Fpt
open MvPolynomial
noncomputable section

theorem re_exists_decidable {A B : Type} [Primcodable A] [Primcodable B] [Inhabited B]
    (r : A → B → Prop) (hr : ComputablePred (fun x : A × B => r x.1 x.2)) :
    REPred (fun a => ∃ b, r a b) := by
  classical
  let d (n : ℕ) : B := (Encodable.decode n).getD default
  have hd : Primrec d := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have has (b : B) : d (Encodable.encode b) = b := by simp [d]
  let p (a : A) (n : ℕ) := r a (d n)
  have hc : ComputablePred (fun x : A × ℕ => p x.1 x.2) := by
    apply ComputablePred.computable_of_manyOneReducible _ hr
    exact ⟨fun x => (x.1,d x.2), (Primrec.fst.pair (hd.comp Primrec.snd)).to_comp, fun _ => Iff.rfl⟩
  have search : Partrec (fun a => Nat.rfind (fun n => Part.some (decide (p a n)))) :=
    Partrec.rfind hc.decide.partrec
  have h := search.dom_re
  apply h.of_eq
  intro a
  constructor
  · intro H
    obtain ⟨n,hn,_⟩ := Nat.rfind_dom.mp H
    refine ⟨d n, ?_⟩
    exact of_decide_eq_true (Part.mem_some_iff.mp hn).symm
  · rintro ⟨b,hb⟩
    apply Nat.rfind_dom.mpr
    refine ⟨Encodable.encode b, Part.mem_some_iff.mpr ?_, fun _ => trivial⟩
    simp [p, has,hb]

/-- An arithmetical presentation whose addition, multiplication and equivalence
of codes are primitive recursive. Constants have codes by surjectivity. -/
structure RingPresentation (A K : Type) [Primcodable A] [CommRing K] where
  val : A → K
  onto : Function.Surjective val
  add : A → A → A
  mul : A → A → A
  add_prim : Primrec₂ add
  mul_prim : Primrec₂ mul
  add_val : ∀ a b, val (add a b) = val a + val b
  mul_val : ∀ a b, val (mul a b) = val a * val b
  equal_prim : PrimrecRel (fun a b => val a = val b)

namespace RingPresentation
variable {A K B ι : Type} [Primcodable A] [Primcodable B] [CommRing K] (P : RingPresentation A K)

/-- Enumerability is tested on all codes, including equivalent codes. -/
def CE {n} (s : (Fin n → K) → Prop) : Prop :=
  REPred (fun x : Fin n → A => s (P.val ∘ x))

private theorem term_code (t : Term ι) (v : ι → B → A) (hv : ∀ i, Primrec (v i)) :
    ∃ f : B → A, Primrec f ∧ ∀ b, P.val (f b) = eval₂Hom (Int.castRingHom K) (fun i => P.val (v i b)) t := by
  induction t using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨z,hz⟩ := P.onto (a : K)
    exact ⟨fun _ => z, Primrec.const _, fun b => by simpa using hz⟩
  | add x y hx hy =>
    obtain ⟨f,hf,hf'⟩ := hx
    obtain ⟨g,hg,hg'⟩ := hy
    exact ⟨fun b => P.add (f b) (g b), P.add_prim.comp hf hg,
      fun b => by simp [P.add_val,hf',hg']⟩
  | mul_X x i hx =>
    obtain ⟨f,hf,hf'⟩ := hx
    exact ⟨fun b => P.mul (f b) (v i b), P.mul_prim.comp hf (hv i),
      fun b => by simp [P.mul_val,hf']⟩

theorem matrix_decidable (m : MatrixFormula ι) (v : ι → B → A) (hv : ∀ i, Primrec (v i)) :
    PrimrecPred (fun b => m.Realize (fun i => P.val (v i b))) := by
  induction m with
  | eqn t u =>
    obtain ⟨f,hf,hf'⟩ := P.term_code t v hv
    obtain ⟨g,hg,hg'⟩ := P.term_code u v hv
    exact (P.equal_prim.comp hf hg).of_eq (fun b => by simp [MatrixFormula.Realize,hf',hg'])
  | neg m hm => exact hm.not
  | conj m n hm hn => exact hm.and hn
  | disj m n hm hn => exact hm.or hn

/-- All existential formulas with fixed ring parameters are computably enumerable. -/
theorem realize_ce [Inhabited A] {n} {I : Type} (v : I → K) (φ : EFormula (Fin n ⊕ I)) :
    P.CE (fun x => φ.Realize (Sum.elim x v)) := by
  choose code hcode using fun i => P.onto (v i)
  let f (i : (Fin n ⊕ I) ⊕ Fin φ.witnesses) (x : (Fin n → A) × (Fin φ.witnesses → A)) : A :=
    match i with
    | .inl (.inl j) => x.1 j
    | .inl (.inr j) => code j
    | .inr j => x.2 j
  have hf (i) : Primrec (f i) := by
    rcases i with (j|j)|j
    · exact Primrec.fin_app.comp Primrec.fst (Primrec.const j)
    · exact Primrec.const _
    · exact Primrec.fin_app.comp Primrec.snd (Primrec.const j)
  have h := re_exists_decidable (fun (x : Fin n → A) w =>
    φ.matrix.Realize (fun i => P.val (f i (x,w)))) (P.matrix_decidable _ _ hf).computablePred
  apply h.of_eq
  intro x
  have he (w : Fin φ.witnesses → A) :
      (fun i => P.val (f i (x,w))) = Sum.elim (Sum.elim (P.val ∘ x) v) (P.val ∘ w) := by
    funext i
    rcases i with (j|j)|j
    · rfl
    · exact hcode j
    · rfl
  simp only [he, EFormula.Realize]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨P.val ∘ w, hw⟩
  · rintro ⟨w,hw⟩
    choose a ha using fun j => P.onto (w j)
    exact ⟨a, by simpa only [show P.val ∘ a = w from funext ha] using hw⟩

end RingPresentation
end
end Fpt
