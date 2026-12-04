import Fpt.Section02.Arithmetic
import Fpt.References.Pasten
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Section 2.6. The bijection between prime-field polynomials and natural
numbers, the two-field-test formula, and the final evaluation formula. -/

namespace Fpt.Encoding
open Polynomial
open scoped BigOperators
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

def primeEval (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (f : Polynomial (ZMod p)) (t : K) : K :=
  f.eval₂ (ZMod.castHom (dvd_refl p) K) t

def digits (f : Polynomial (ZMod p)) : List ℕ :=
  if f = 0 then [] else List.ofFn (fun i : Fin (f.natDegree+1) => (f.coeff i).val)

def code (f : Polynomial (ZMod p)) : ℕ := Nat.ofDigits p (digits f)

def fromDigits (p : ℕ) (a : List ℕ) : Polynomial (ZMod p) :=
  Polynomial.ofFn a.length (fun i => (a.get i : ZMod p))

def decode (p n : ℕ) : Polynomial (ZMod p) := fromDigits p (p.digits n)

theorem digits_code (f : Polynomial (ZMod p)) : p.digits (code f) = digits f := by
  apply Nat.digits_ofDigits p hp.out.one_lt
  · intro a ha
    unfold digits at ha
    split at ha
    · simp at ha
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact ZMod.val_lt _
  · by_cases hf : f = 0
    · simp [digits,hf]
    · unfold digits
      rw [ite_eq_right hf]
      intro _
      rw [List.getLast_ofFn_succ]
      simpa using (Polynomial.leadingCoeff_ne_zero.mpr hf)

@[simp] theorem decode_code (f : Polynomial (ZMod p)) : decode p (code f) = f := by
  rw [decode, digits_code]
  by_cases hf : f = 0
  · subst f
    have h : digits (0 : Polynomial (ZMod p)) = [] := by simp [digits]
    rw [h]
    apply Polynomial.ofFn_zero'
  · rw [digits, ite_eq_right hf]
    ext i
    by_cases hi : i < f.natDegree+1
    · unfold fromDigits
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (by rwa [List.length_ofFn])]
      simp only [List.get_eq_getElem, List.getElem_ofFn, ZMod.natCast_zmod_val]
    · have hif : f.natDegree < i := by omega
      unfold fromDigits
      rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by rw [List.length_ofFn]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt hif]

theorem code_injective : Function.Injective (code (p := p)) :=
  Function.LeftInverse.injective decode_code

theorem digits_fromDigits {a : List ℕ} (ha : ∀ d ∈ a, d < p)
    (hlast : ∀ h : a ≠ [], a.getLast h ≠ 0) : digits (fromDigits p a) = a := by
  by_cases ha₀ : a = []
  · subst a
    have hnil : fromDigits p [] = 0 := Polynomial.ofFn_zero' _
    simp [hnil,digits]
  let j := a.length-1
  have hj : j < a.length := by
    have := List.length_pos_iff.mpr ha₀
    omega
  have hlast' : a[j] ≠ 0 := by simpa [List.getLast_eq_getElem,j] using hlast ha₀
  have he (i : ℕ) (hi : i < a.length) : (fromDigits p a).coeff i = (a[i] : ZMod p) := by
    unfold fromDigits
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
    rfl
  have hval (i : ℕ) (hi : i < a.length) : (↑a[i] : ZMod p).val = a[i] :=
    ZMod.val_natCast_of_lt (ha _ (List.getElem_mem hi))
  have htop : (fromDigits p a).coeff j ≠ 0 := by
    rw [he _ hj]
    intro h
    exact hlast' ((hval _ hj).symm.trans ((congrArg ZMod.val h).trans ZMod.val_zero))
  have hnd : (fromDigits p a).natDegree = j := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ htop
    have hdeg := Polynomial.ofFn_natDegree_lt (R := ZMod p) (show 1 ≤ a.length by omega)
      (fun i => (a.get i : ZMod p))
    change (Polynomial.ofFn a.length _).natDegree ≤ _
    omega
  have hn : fromDigits p a ≠ 0 := fun h => htop (by simp [h])
  rw [digits, ite_eq_right hn]
  apply List.ext_getElem
  · simp only [List.length_ofFn,hnd]
    omega
  · intro i hi hi'
    rw [List.getElem_ofFn,he _ hi', hval i hi']

@[simp] theorem code_decode (n : ℕ) : code (decode p n) = n := by
  rw [code,decode,digits_fromDigits, Nat.ofDigits_digits]
  · exact fun _ => Nat.digits_lt_base hp.out.one_lt
  · exact fun h => Nat.getLast_digit_ne_zero p (Nat.digits_ne_nil_iff_ne_zero.mp h)

/-- Division by the monic parameter gives the decomposition used in
Proposition 2.27 for (h=(T^Q-T)^λ). -/
theorem exists_decomposition {k : Type*} [Field k] (h : Polynomial k)
    (hh : h.Monic) (hD : 0 < h.natDegree) (f : Polynomial k) :
    ∃ a : Fin h.natDegree → Polynomial k,
      f = ∑ j : Fin h.natDegree, X^(j:ℕ) * (a j).comp h := by
  classical
  have small (r : Polynomial k) (hr : r.natDegree < h.natDegree) :
      r = ∑ j : Fin h.natDegree, X^(j:ℕ) * C (r.coeff j) := by
    apply (r.as_sum_range_C_mul_X_pow' hr).trans
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  by_cases hf : f.natDegree < h.natDegree
  · exact ⟨fun i => C (f.coeff i), by simpa using small f hf⟩
  · let q := f /ₘ h
    let r := f %ₘ h
    have hq : q.natDegree < f.natDegree := by
      change (f /ₘ h).natDegree < _
      rw [natDegree_divByMonic _ hh]
      omega
    have hr : r.natDegree < h.natDegree :=
      natDegree_modByMonic_lt f hh (fun e => by simp [e] at hD)
    obtain ⟨a,ha⟩ := exists_decomposition h hh hD q
    refine ⟨fun i => C (r.coeff i) + X*a i, ?_⟩
    calc
      f = r + h*q := (modByMonic_add_div f h).symm
      _ = _ := by
        nth_rw 1 [small r hr, ha]
        simp only [add_comp, C_comp, mul_comp, X_comp, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
termination_by f.natDegree

/-- The conjunction in (2.8). Its free ring variables are (c,x,u).
`R` is the translated seven-place numerical relation with parameter (u). -/
def packedFormula (Q ℓ : ℕ) (R : EFormula (Fin 8)) (Bound : EFormula (Fin 3))
    (Pow : EFormula (Fin 4)) (Φ : BinaryFormula) : EFormula (Fin 3) :=
  let free := fun i : Fin 3 => (MvPolynomial.X (.inl i) : Term (Fin 3 ⊕ Fin 12))
  let w := fun i : Fin 12 => (MvPolynomial.X (.inr i) : Term (Fin 3 ⊕ Fin 12))
  let c := free 0
  let x := free 1
  let u := free 2
  let γ := u^Q-u
  let cStar := w 0
  let zN := w 1
  let zM := w 2
  let zβ := w 3
  let zCx := w 4
  let zCw := w 5
  let U := w 6
  let V := w 7
  let W := w 8
  let Y := w 9
  let x₁ := w 10
  let x₂ := w 11
  (Arithmetic.allFin 12 ![R.call ![c,cStar,zN,zM,zβ,zCx,zCw,u],
    Bound.call ![x,u,zCx], Bound.call ![W,u,zCw], Pow.call ![1+γ,U,zN,u],
    Pow.call ![γ,V,zM,u], Pow.call ![γ,Y,zβ,u],
    EFormula.neAtom V 1, EFormula.atom ((V-1)*x₁) ((W-U)^ℓ), Φ.call ![x₁,u],
    EFormula.neAtom Y 0, EFormula.atom (Y^2*x₂) (W-1-Y*x), Φ.call ![γ*x₂^ℓ,u]]).quantify

/-- The final recombination (2.9). The polynomial index and the field value
both use the same arity (D=Qλ). -/
def evalFormula (D : ℕ) (Δ : EFormula (Fin (D+1+1)))
    (packed : EFormula (Fin 3)) : EFormula (Fin 3) :=
  let free := fun i : Fin 3 => (MvPolynomial.X (.inl i) : Term (Fin 3 ⊕ Fin (D+D)))
  let c := free 0
  let x := free 1
  let u := free 2
  let cs := fun i : Fin D => (MvPolynomial.X (.inr (i.castAdd D)) : Term (Fin 3 ⊕ Fin (D+D)))
  let xs := fun i : Fin D => (MvPolynomial.X (.inr (i.natAdd D)) : Term (Fin 3 ⊕ Fin (D+D)))
  let rel := Δ.call (Fin.snoc (Fin.cons c cs) u)
  let value := EFormula.atom x (∑ j : Fin D, u^(j:ℕ)*xs j)
  ((rel.conj value).conj (Arithmetic.allFin D (fun j => packed.call ![cs j,xs j,u]))).quantify

end
end Fpt.Encoding
