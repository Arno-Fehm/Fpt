import Fpt.References.RationalPresentation
import Mathlib.Computability.Halting

/-! Pasten, Corollary 3.34, for a finite-constant rational function field.
In a listable presentation only the graphs of the basic symbols and equality
are required to be computably enumerable. The presentation itself may
assign arbitrarily many natural-number names to a field element. -/

namespace Fpt.Pasten
noncomputable section
open Encodable Nat.Partrec Polynomial

/-- The graph conditions of a listing in the ring language. The singleton
fibres of the named constants automatically satisfy the same condition. -/
structure Listing (K : Type) [CommRing K] where
  val : ℕ → K
  onto : Function.Surjective val
  equal : REPred (fun z : ℕ × ℕ => val z.1 = val z.2)
  add : REPred (fun z : (ℕ × ℕ) × ℕ => val z.2 = val z.1.1 + val z.1.2)
  mul : REPred (fun z : (ℕ × ℕ) × ℕ => val z.2 = val z.1.1 * val z.1.2)

def Listing.CE {K : Type} [CommRing K] (L : Listing K) {n : ℕ} (s : (Fin n → K) → Prop) : Prop :=
  REPred (fun x : Fin n → ℕ => s (L.val ∘ x))

/-- Enumerability with respect to all listable presentations. -/
def TotallyListable {K : Type} [CommRing K] {n : ℕ} (s : (Fin n → K) → Prop) : Prop :=
  ∀ L : Listing K, L.CE s

/-- Unbounded search supplies a computable selector for a decidable,
total relation on effective codes. -/
private theorem select_code {A B : Type} [Primcodable A] [Primcodable B] [Inhabited B]
    (r : A → B → Prop) (hr : PrimrecRel r) (ht : ∀ a, ∃ b, r a b) :
    ∃ f : A → B, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let d (i : ℕ) : B := (decode i).getD default
  have hd : Primrec d := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  let R (a : A) (n : ℕ) : Prop := r a (d n)
  have hR : PrimrecRel R := hr.comp Primrec.fst (hd.comp Primrec.snd)
  let h (a : A) := Nat.rfind (fun n => Part.some (decide (R a n)))
  have hh : Partrec h := Partrec.rfind hR.computablePred.decide.partrec
  have dom (a : A) : (h a).Dom := by
    obtain ⟨b,hb⟩ := ht a
    apply Nat.rfind_dom.mpr
    refine ⟨encode b, Part.mem_some_iff.mpr ?_, fun _ => trivial⟩
    simp [R,d,hb]
  let n (a : A) := (h a).get (dom a)
  have hn : Computable n := hh.of_eq_tot (fun a => Part.get_mem (dom a))
  exact ⟨d ∘ n,hd.to_comp.comp hn,fun a =>
    of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (dom a)))).symm⟩

private theorem select_re {A B : Type} [Primcodable A] [Primcodable B] [Inhabited B]
    (r : A → B → Prop) (hr : REPred (fun z : A × B => r z.1 z.2)) (ht : ∀ a, ∃ b, r a b) :
    ∃ f : A → B, Computable f ∧ ∀ a, r a (f a) := by
  classical
  obtain ⟨c,hc⟩ := Code.exists_code.mp hr
  have h (z : A × B) : (c.eval (encode z)).Dom ↔ r z.1 z.2 := by rw [hc]; simp [Part.dom_iff_mem]
  let R (a : A) (v : B × ℕ) : Prop := (Code.evaln v.2 c (encode (a,v.1))).isSome
  have hR : PrimrecRel R := by
    let f (z : A × (B × ℕ)) := Code.evaln z.2.2 c (encode (z.1,z.2.1))
    have hf : Primrec f := Code.primrec_evaln.comp (((Primrec.snd.comp Primrec.snd).pair (Primrec.const c)).pair
      (Primrec.encode.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))))
    exact Primrec.eq.comp (Primrec.option_isSome.comp hf) (Primrec.const true)
  have tot (a : A) : ∃ u, R a u := by
    obtain ⟨b,hb⟩ := ht a
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp ((h (a,b)).mpr hb)
    obtain ⟨j,hj⟩ := Code.evaln_complete.mp hv
    exact ⟨(b,j), Option.isSome_iff_exists.mpr ⟨v,hj⟩⟩
  obtain ⟨g,hg,hg'⟩ := select_code R hR tot
  refine ⟨fun a => (g a).1,Computable.fst.comp hg,?_⟩
  intro a
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (hg' a)
  exact (h (a,(g a).1)).mp (Code.evaln_sound (show v ∈ Code.evaln (g a).2 c (encode (a,(g a).1)) from hv)).1

private theorem computable_fold {B A : Type} [Primcodable A] [Primcodable B] [Inhabited B]
    (f : B → A → A) (hf : Computable₂ f) (a : A) : Computable (fun l : List B => l.foldr f a) := by
  let step (v : List B × A) := (v.1.tail,f v.1.head! v.2)
  have hs : Computable step := ((Primrec.list_tail.comp Primrec.fst).to_comp).pair
    (hf.comp ((Primrec.list_headI.comp Primrec.fst).to_comp) Computable.snd)
  have iter (l : List B) (b : A) : step^[l.length] (l,b) = ([],l.foldl (fun x y => f y x) b) := by
    induction l generalizing b with
    | nil => rfl
    | cons y l ih =>
      rw [List.length_cons,Function.iterate_succ_apply]
      exact ih (f y b)
  let init (l : List B) := (l.reverse,a)
  have hi : Computable init := Computable.list_reverse.pair (Computable.const a)
  have hr := Computable.nat_rec (h := fun (_ : List B) (y : ℕ × (List B × A)) => step y.2)
    Computable.list_length hi (hs.comp (Computable.snd.comp Computable.snd))
  apply (Computable.snd.comp hr).of_eq
  intro l
  have run (j) : Nat.rec (motive := fun _ => List B × A) (init l) (fun _ v => step v) j = step^[j] (init l) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step (Nat.rec (motive := fun _ => List B × A) (init l) (fun _ v => step v) j) = _
      rw [ih,Function.iterate_succ_apply']
  change (Nat.rec (motive := fun _ => List B × A) (init l) (fun _ v => step v) l.length).2 = _
  rw [run]
  have hw := congrArg Prod.snd (iter l.reverse a)
  simpa [init,List.foldl_reverse] using hw

private theorem listable_matches {k : Type} [Field k] [Finite k] [Primcodable k]
    (L : Listing (RatFunc k)) :
    REPred (fun z : ℕ × RationalCodes.Code k => L.val z.1 = RationalCodes.val z.2) := by
  let : Inhabited k := ⟨0⟩
  obtain ⟨add,ha,va⟩ := select_re (fun z : ℕ × ℕ => fun v => L.val v = L.val z.1 + L.val z.2)
    L.add (fun z => L.onto _)
  obtain ⟨mul,hm,vm⟩ := select_re (fun z : ℕ × ℕ => fun v => L.val v = L.val z.1 * L.val z.2)
    L.mul (fun z => L.onto _)
  obtain ⟨t,ht⟩ := L.onto RatFunc.X
  obtain ⟨z,hz⟩ := L.onto 0
  obtain ⟨o,ho⟩ := L.onto 1
  choose c hc using fun b : k => L.onto (RatFunc.C b)
  let power (i : ℕ) : ℕ := Nat.rec o (fun _ y => mul (y,t)) i
  have hp : Computable power := Computable.nat_rec (h := fun (_ : ℕ) v => mul (v.2,t))
    Computable.id (Computable.const _) (hm.comp ((Computable.snd.comp Computable.snd).pair (Computable.const t)))
  have pv (n : ℕ) : L.val (power n) = RatFunc.X^n := by
    induction n with
    | zero => simpa [power] using ho
    | succ n ih => change L.val (mul (power n,t)) = _; rw [vm]; simp [ih,ht,pow_succ]
  let mon (v : ℕ × k) := mul (c v.2,power v.1)
  have hm' : Computable mon := hm.comp (((Primrec.dom_finite c).comp Primrec.snd).to_comp.pair (hp.comp Computable.fst))
  let ev (l : PolynomialCodes.Code k) := l.foldr (fun b y => add (mon b,y)) z
  have hv : Computable ev := computable_fold (fun b y => add (mon b,y)) (ha.comp ((hm'.comp Computable.fst).pair Computable.snd)) z
  have ve (l : PolynomialCodes.Code k) : L.val (ev l) = algebraMap (Polynomial k) (RatFunc k) (PolynomialCodes.val l) := by
    induction l with
    | nil => simpa [ev] using hz
    | cons b l ih =>
      change L.val (add (mon b,ev l)) = _
      rw [va]
      simp only [mon,vm,hc,pv,ih,PolynomialCodes.val_cons,map_add,←C_mul_X_pow_eq_monomial,map_mul,map_pow]
      simp
  let in₁ (x : ℕ × RationalCodes.Code k) := mul (x.1,ev (RationalCodes.safe x.2.2))
  let in₂ (x : ℕ × RationalCodes.Code k) := ev x.2.1
  have h₁ : Computable in₁ := hm.comp (Computable.fst.pair (hv.comp (RationalCodes.safe_prim.comp (Primrec.snd.comp Primrec.snd)).to_comp))
  have h₂ : Computable in₂ := hv.comp (Computable.fst.comp Computable.snd)
  have h : REPred (fun x => L.val (in₁ x) = L.val (in₂ x)) := Partrec.comp L.equal (h₁.pair h₂)
  apply h.of_eq
  intro x
  change L.val (mul (x.1,ev (RationalCodes.safe x.2.2))) = L.val (ev x.2.1) ↔ _
  rw [vm,ve]
  simp only [ve]
  exact (eq_div_iff (RatFunc.algebraMap_ne_zero (RationalCodes.safe_ne _))).symm

private theorem tuple_map {A B : Type} [Primcodable A] [Primcodable B] {n : ℕ} {f : A → B}
    (h : Computable f) : Computable (fun v : Fin n → A => f ∘ v) :=
  (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn (fun i => h.comp
    (Primrec.fin_app.comp Primrec.id (Primrec.const i)).to_comp))).of_eq (fun _ => by ext; simp)

/-- Computable translations preserve represented elements in both directions
even for a listing for which only enumerable graphs have been supplied. -/
theorem listing_equivalent {k : Type} [Field k] [Finite k] [Primcodable k] (L : Listing (RatFunc k)) :
    (∃ f : ℕ → RationalCodes.Code k, Computable f ∧ ∀ i, L.val i = RationalCodes.val (f i)) ∧
    (∃ g : RationalCodes.Code k → ℕ, Computable g ∧ ∀ i, RationalCodes.val i = L.val (g i)) := by
  have h := listable_matches L
  refine ⟨select_re _ h (fun i => (RationalCodes.onto _).imp fun _ hi => hi.symm),?_⟩
  have h' : REPred (fun z : RationalCodes.Code k × ℕ => L.val z.2 = RationalCodes.val z.1) :=
    Partrec.comp h (Computable.snd.pair Computable.fst)
  exact select_re _ (h'.of_eq (fun _ => eq_comm)) (fun j => (L.onto _).imp fun _ hj => hj.symm)

/-- A listable presentation and the sparse rational-function codes have
exactly the same computably enumerable sets in each finite arity. -/
theorem listing_ce_iff {k : Type} [Field k] [Finite k] [Primcodable k] (L : Listing (RatFunc k))
    {n : ℕ} (s : (Fin n → RatFunc k) → Prop) : L.CE s ↔ RationalCodes.presentation.CE s := by
  obtain ⟨⟨f,hf,hv⟩,⟨g,hg,hw⟩⟩ := listing_equivalent L
  constructor
  · intro h
    have rr : REPred (fun v : Fin n → RationalCodes.Code k => s (L.val ∘ g ∘ v)) :=
      Partrec.comp h (tuple_map hg)
    exact rr.of_eq (fun v => iff_of_eq (congrArg s (funext (fun j => (hw (v j)).symm))))
  · intro h
    have rr : REPred (fun v : Fin n → ℕ => s (RationalCodes.val ∘ f ∘ v)) :=
      Partrec.comp (show REPred _ from h) (tuple_map hf)
    exact rr.of_eq (fun v => iff_of_eq (congrArg s (funext (fun j => (hv (v j)).symm))))

/-- A primitive recursive ring presentation determines a natural-number
listing. Invalid natural codes are mapped to a fixed element. -/
theorem exists_listing {A K : Type} [Primcodable A] [CommRing K] (P : RingPresentation A K) :
    Nonempty (Listing K) := by
  let : Inhabited A := ⟨(P.onto 0).choose⟩
  let d (j : ℕ) : A := (decode j).getD default
  have hd : Primrec d := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  refine ⟨⟨P.val ∘ d,?_,(P.equal_prim.comp (hd.comp Primrec.fst) (hd.comp Primrec.snd)).computablePred.to_re,?_,?_⟩⟩
  · intro x
    obtain ⟨v,hv⟩ := P.onto x
    exact ⟨encode v,by simp [d,hv]⟩
  · let h := P.equal_prim.comp (hd.comp Primrec.snd)
      (P.add_prim.comp (hd.comp (Primrec.fst.comp Primrec.fst)) (hd.comp (Primrec.snd.comp Primrec.fst)))
    exact h.computablePred.to_re.of_eq (fun _ => by simp [P.add_val])
  · let h := P.equal_prim.comp (hd.comp Primrec.snd)
      (P.mul_prim.comp (hd.comp (Primrec.fst.comp Primrec.fst)) (hd.comp (Primrec.snd.comp Primrec.fst)))
    exact h.computablePred.to_re.of_eq (fun _ => by simp [P.mul_val])

theorem totallyListable_iff {k : Type} [Field k] [Finite k] [Primcodable k]
    {n : ℕ} (s : (Fin n → RatFunc k) → Prop) : TotallyListable s ↔ RationalCodes.presentation.CE s := by
  obtain ⟨L⟩ := exists_listing (RationalCodes.presentation (k := k))
  exact ⟨fun h => (listing_ce_iff L s).mp (h L),fun h L => (listing_ce_iff L s).mpr h⟩

end
end Fpt.Pasten
