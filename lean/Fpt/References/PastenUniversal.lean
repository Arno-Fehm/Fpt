import Fpt.References.ComputablePresentation

/-! A universal computably enumerable set with field-valued program tags.
A code class may have many representatives, so universality is expressed
using a witness representing the input element. -/
namespace Fpt.Pasten
open Encodable Nat.Partrec
noncomputable section
variable {A K : Type} [Primcodable A] [Inhabited A] [CommRing K]

def universal (P : RingPresentation A K) (b : ℕ → A) (x : Fin 2 → K) : Prop :=
  ∃ c : Code, ∃ a : A, x 1 = P.val (b (encode c)) ∧ P.val a = x 0 ∧
    (c.eval (encode a)).Dom

theorem universal_ce (P : RingPresentation A K) (b : ℕ → A) (hb : Primrec b) :
    P.CE (universal P b) := by
  classical
  let W := (Code × A) × ℕ
  let R (v : Fin 2 → A) (w : W) : Prop :=
    P.val (v 1) = P.val (b (encode w.1.1)) ∧ P.val w.1.2 = P.val (v 0) ∧
    (Code.evaln w.2 w.1.1 (encode w.1.2)).isSome
  have hR : PrimrecPred (fun z : (Fin 2 → A) × W => R z.1 z.2) := by
    let left : ((Fin 2 → A) × W) → Code := fun z => z.2.1.1
    let right : ((Fin 2 → A) × W) → A := fun z => z.2.1.2
    have hl : Primrec left := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hr : Primrec right := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have ht : Primrec (fun z : (Fin 2 → A) × W => z.2.2) := Primrec.snd.comp Primrec.snd
    have hstep := Code.primrec_evaln.comp ((ht.pair hl).pair (Primrec.encode.comp hr))
    exact (P.equal_prim.comp (Primrec.fin_app.comp Primrec.fst (Primrec.const 1)) (hb.comp (Primrec.encode.comp hl))).and
      ((P.equal_prim.comp hr (Primrec.fin_app.comp Primrec.fst (Primrec.const 0))).and
        ((Primrec.eq.comp (Primrec.option_isSome.comp hstep) (Primrec.const true))))
  apply (re_exists_decidable R hR.computablePred).of_eq
  intro v
  constructor
  · rintro ⟨⟨⟨c,a⟩,n⟩,ht,ha,hstep⟩
    refine ⟨c,a,ht,ha,?_⟩
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp hstep
    exact (Code.evaln_sound (show m ∈ Code.evaln n c _ from hm)).1
  · rintro ⟨c,a,ht,ha,hdom⟩
    obtain ⟨m,hm⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨n,hn⟩ := Code.evaln_complete.mp hm
    exact ⟨((c,a),n),ht,ha,Option.isSome_iff_exists.mpr ⟨m,hn⟩⟩

omit [Inhabited A] in
theorem universal_section (P : RingPresentation A K) (b : ℕ → A)
    (hi : Function.Injective (P.val ∘ b)) (s : (Fin 1 → K) → Prop) (h : P.CE s) :
    ∃ t : K, ∀ y : K, universal P b ![y,t] ↔ s (fun _ => y) := by
  have hconst : Primrec (fun a : A => fun _ : Fin 1 => a) := Primrec.fin_curry.mpr Primrec₂.left
  have h' : REPred (fun a : A => s (fun _ => P.val a)) := Partrec.comp (show REPred _ from h) hconst.to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp h'
  have hcode (a : A) : (c.eval (encode a)).Dom ↔ s (fun _ => P.val a) := by
    rw [hc]
    simp [Part.dom_iff_mem]
  refine ⟨P.val (b (encode c)),?_⟩
  intro y
  constructor
  · rintro ⟨c',a,ht,ha,hc'⟩
    change P.val (b (encode c)) = P.val (b (encode c')) at ht
    have hcc : c = c' := encode_injective (hi ht)
    subst c'
    change P.val a = y at ha
    rwa [← ha, ← hcode]
  · intro hy
    obtain ⟨a,ha⟩ := P.onto y
    exact ⟨c,a,rfl,ha,(hcode a).mpr (by rwa [ha])⟩

end
end Fpt.Pasten
