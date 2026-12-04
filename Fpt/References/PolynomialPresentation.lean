import Fpt.References.ComputablePresentation
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! A standard effective presentation of a polynomial ring over a finite field.
A polynomial code is a finite list of exponent/coefficient pairs; order,
repetitions and zero coefficients have no significance. -/

namespace Fpt.PolynomialCodes
open Polynomial
variable {k : Type} [Field k]
abbrev Code (k : Type) := List (ℕ × k)

noncomputable def val : Code k → Polynomial k
  | [] => 0
  | (n,a)::l => monomial n a + val l

@[simp] theorem val_nil : val ([] : Code k) = 0 := rfl
@[simp] theorem val_cons (m : ℕ × k) (l : Code k) :
    val (m :: l) = monomial m.1 m.2 + val l := rfl

@[simp] theorem val_append (a b : Code k) : val (a ++ b) = val a + val b := by
  induction a with
  | nil => simp
  | cons h t ih => simp [ih,add_assoc]

theorem onto : Function.Surjective (val (k := k)) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a ++ b, val_append ..⟩
  | monomial n a => exact ⟨[(n,a)], by simp⟩

def monMul (m n : ℕ × k) : ℕ × k := (m.1+n.1,m.2*n.2)

def mul (a b : Code k) : Code k := a.flatMap (fun m => b.map (monMul m))

private theorem mon_val (m : ℕ × k) (b : Code k) :
    val (b.map (monMul m)) = monomial m.1 m.2 * val b := by
  induction b with
  | nil => simp
  | cons n b ih => simp [monMul, ih, mul_add, monomial_mul_monomial]

@[simp] theorem val_mul (a b : Code k) : val (mul a b) = val a * val b := by
  induction a with
  | nil => simp [mul]
  | cons m a ih =>
    change val (b.map (monMul m) ++ mul a b) = _
    simp [ih,mon_val,add_mul]

def coeff (l : Code k) (n : ℕ) : k :=
  l.foldr (fun m a => (if m.1 = n then m.2 else 0) + a) 0

theorem val_coeff (l : Code k) (n : ℕ) : (val l).coeff n = coeff l n := by
  induction l with
  | nil => simp [coeff]
  | cons m l ih => rw [val_cons, coeff_add, coeff_monomial, ih]; rfl

private theorem zero_outside (l : Code k) {n : ℕ} (hn : ∀ m ∈ l, m.1 ≠ n) : coeff l n = 0 := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have hm := hn m (by simp)
    change (if m.1 = n then m.2 else 0) + coeff l n = 0
    rw [ite_eq_right hm, zero_add, ih (fun t ht => hn t (by simp [ht]))]

theorem val_eq_iff (a b : Code k) :
    val a = val b ↔ ∀ m ∈ a ++ b, coeff a m.1 = coeff b m.1 := by
  constructor
  · intro h m hm
    rw [← val_coeff, ← val_coeff,h]
  · intro h
    ext n
    rw [val_coeff,val_coeff]
    by_cases hm : ∃ m ∈ a ++ b, m.1 = n
    · obtain ⟨m,hm,rfl⟩ := hm
      exact h m hm
    · push Not at hm
      rw [zero_outside a (fun m h => hm m (List.mem_append_left _ h)),
        zero_outside b (fun m h => hm m (List.mem_append_right _ h))]

section Computability
variable [Finite k] [Primcodable k]

private theorem fieldAdd : Primrec₂ ((· + ·) : k → k → k) := Primrec.dom_finite _
private theorem fieldMul : Primrec₂ ((· * ·) : k → k → k) := Primrec.dom_finite _

theorem monMul_prim : Primrec₂ (monMul (k := k)) :=
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
  (fieldMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem mul_prim : Primrec₂ (mul (k := k)) := by
  change Primrec (fun p : Code k × Code k => p.1.flatMap (fun m => p.2.map (monMul m)))
  apply Primrec.list_flatMap Primrec.fst
  change Primrec (fun p : (Code k × Code k) × (ℕ × k) => p.1.2.map (monMul p.2))
  exact Primrec.list_map (Primrec.snd.comp Primrec.fst)
    (monMul_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem coeff_prim : Primrec₂ (coeff (k := k)) := by
  change Primrec (fun p : Code k × ℕ => p.1.foldr
    (fun m a => (if m.1 = p.2 then m.2 else 0) + a) 0)
  apply Primrec.list_foldr (h := fun (p : Code k × ℕ) (x : (ℕ × k) × k) =>
    (if x.1.1 = p.2 then x.1.2 else 0) + x.2) Primrec.fst (Primrec.const (0 : k))
  exact fieldAdd.comp
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)) (Primrec.snd.comp Primrec.snd)

theorem equal_prim : PrimrecRel (fun a b : Code k => val a = val b) := by
  have he : PrimrecRel (fun (m : ℕ × k) (p : Code k × Code k) => coeff p.1 m.1 = coeff p.2 m.1) :=
    Primrec.eq.comp (coeff_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (coeff_prim.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  exact (he.forall_mem_list.comp Primrec.list_append Primrec.id).of_eq
    (fun p => (val_eq_iff p.1 p.2).symm)

noncomputable def presentation : RingPresentation (Code k) (Polynomial k) where
  val := val
  onto := onto
  add := List.append
  mul := mul
  add_prim := Primrec.list_append
  mul_prim := mul_prim
  add_val := val_append
  mul_val := val_mul
  equal_prim := equal_prim

end Computability
end Fpt.PolynomialCodes
