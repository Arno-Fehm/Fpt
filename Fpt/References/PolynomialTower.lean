import Fpt.References.PolynomialPresentation

/-! Effective polynomial arithmetic over an already presented ring. Iterating
the construction supplies the two-variable polynomial ring used to check the
coefficient certificates in §2.7. -/
namespace Fpt.RingPresentation
open Polynomial
noncomputable section
variable {A R : Type} [Primcodable A] [CommRing R] (P : RingPresentation A R)

abbrev PolyCode (A : Type) := List (ℕ × A)
def polyVal : PolyCode A → Polynomial R
  | [] => 0
  | (n,c)::l => monomial n (P.val c) + polyVal l

@[simp] theorem polyVal_nil : P.polyVal [] = 0 := rfl
@[simp] theorem polyVal_cons (m : ℕ × A) (l : PolyCode A) :
    P.polyVal (m::l) = monomial m.1 (P.val m.2) + P.polyVal l := rfl
@[simp] theorem polyVal_append (l l' : PolyCode A) :
    P.polyVal (l++l') = P.polyVal l + P.polyVal l' := by
  induction l with
  | nil => simp
  | cons m l ih => simp [ih,add_assoc]

theorem polyVal_onto : Function.Surjective P.polyVal := by
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a,rfl⟩ := hf
    obtain ⟨b,rfl⟩ := hg
    exact ⟨a++b, P.polyVal_append ..⟩
  | monomial n x =>
    obtain ⟨a,rfl⟩ := P.onto x
    exact ⟨[(n,a)],by simp⟩

def termMul (a b : ℕ × A) : ℕ × A := (a.1+b.1,P.mul a.2 b.2)
def polyMul (a b : PolyCode A) := a.flatMap (fun m => b.map (P.termMul m))
private theorem termMul_val (m : ℕ × A) (l : PolyCode A) :
    P.polyVal (l.map (P.termMul m)) = monomial m.1 (P.val m.2) * P.polyVal l := by
  induction l with
  | nil => simp
  | cons n l ih => simp [termMul,P.mul_val,ih,mul_add,monomial_mul_monomial]
@[simp] theorem polyMul_val (l l' : PolyCode A) :
    P.polyVal (P.polyMul l l') = P.polyVal l * P.polyVal l' := by
  induction l with
  | nil => simp [polyMul]
  | cons m l ih =>
    change P.polyVal (l'.map (P.termMul m) ++ P.polyMul l l') = _
    simp [P.termMul_val,ih,add_mul]

def zeroCode : A := (P.onto 0).choose
@[simp] theorem zeroCode_val : P.val P.zeroCode = 0 := (P.onto 0).choose_spec
def polyCoeff (l : PolyCode A) (n : ℕ) : A :=
  l.foldr (fun m a => if m.1 = n then P.add m.2 a else a) P.zeroCode
@[simp] theorem polyCoeff_val (l : PolyCode A) (n : ℕ) :
    P.val (P.polyCoeff l n) = (P.polyVal l).coeff n := by
  induction l with
  | nil => simp [polyCoeff]
  | cons m l ih =>
    change P.val (if m.1 = n then P.add m.2 (P.polyCoeff l n) else P.polyCoeff l n) = _
    by_cases h : m.1 = n <;> simp [h,ih,P.add_val,coeff_monomial]

private theorem zero_outside {l : PolyCode A} {n : ℕ} (h : ∀ m ∈ l, m.1 ≠ n) :
    (P.polyVal l).coeff n = 0 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp [coeff_monomial,h m (by simp),ih (fun t ht => h t (by simp [ht]))]

theorem polyVal_eq_iff (a b : PolyCode A) :
    P.polyVal a = P.polyVal b ↔ ∀ m ∈ a++b,
        P.val (P.polyCoeff a m.1) = P.val (P.polyCoeff b m.1) := by
  simp only [polyCoeff_val]
  constructor
  · intro h m _
    rw [h]
  · intro h
    ext n
    by_cases hm : ∃ m ∈ a++b, m.1 = n
    · obtain ⟨m,hm,rfl⟩ := hm
      exact h m hm
    · push Not at hm
      rw [P.zero_outside (fun m h => hm m (List.mem_append_left _ h)),
        P.zero_outside (fun m h => hm m (List.mem_append_right _ h))]

theorem termMul_prim : Primrec₂ P.termMul :=
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (P.mul_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem polyMul_prim : Primrec₂ P.polyMul := by
  change Primrec (fun p : PolyCode A × PolyCode A => p.1.flatMap (fun m => p.2.map (P.termMul m)))
  apply Primrec.list_flatMap Primrec.fst
  change Primrec (fun p : (PolyCode A × PolyCode A) × (ℕ × A) => p.1.2.map (P.termMul p.2))
  exact Primrec.list_map (Primrec.snd.comp Primrec.fst)
    (P.termMul_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem polyCoeff_prim : Primrec₂ P.polyCoeff := by
  apply Primrec.list_foldr (h := fun (x : PolyCode A × ℕ) (s : (ℕ × A) × A) =>
    if s.1.1 = x.2 then P.add s.1.2 s.2 else s.2) Primrec.fst (Primrec.const P.zeroCode)
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.fst))
    (P.add_prim.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

theorem polyEqual_prim : PrimrecRel (fun a b : PolyCode A => P.polyVal a = P.polyVal b) := by
  have he : PrimrecRel (fun (m : ℕ × A) (q : PolyCode A × PolyCode A) =>
      P.val (P.polyCoeff q.1 m.1) = P.val (P.polyCoeff q.2 m.1)) :=
    P.equal_prim.comp (P.polyCoeff_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (P.polyCoeff_prim.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  exact (he.forall_mem_list.comp Primrec.list_append Primrec.id).of_eq
    (fun q => (P.polyVal_eq_iff q.1 q.2).symm)

def polynomial : RingPresentation (PolyCode A) (Polynomial R) where
  val := P.polyVal
  onto := P.polyVal_onto
  add := List.append
  mul := P.polyMul
  add_prim := Primrec.list_append
  mul_prim := P.polyMul_prim
  add_val := P.polyVal_append
  mul_val := P.polyMul_val
  equal_prim := P.polyEqual_prim

end
end Fpt.RingPresentation
