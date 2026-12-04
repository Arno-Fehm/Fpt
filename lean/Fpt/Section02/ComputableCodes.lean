import Fpt.Section02.Encoding
import Fpt.References.PolynomialPresentation

/-! Effective conversion between the base-`p` code of Section 2.6 and the
sparse-list presentation used for polynomial arithmetic. -/

namespace Fpt.Encoding
open Polynomial
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]

def sparse (p n : ℕ) : PolynomialCodes.Code (ZMod p) :=
  (List.range (n+1)).map fun i => (i,((n/p^i : ℕ) : ZMod p))

private theorem val_range {k : Type} [Field k] (f : ℕ → k) (d : ℕ) :
    PolynomialCodes.val ((List.range d).map (fun i => (i,f i))) =
      ∑ i ∈ Finset.range d, monomial i (f i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,PolynomialCodes.val_append,ih]
    simp [Finset.sum_range_succ]

theorem sparse_coeff (n i : ℕ) :
    (PolynomialCodes.val (sparse p n)).coeff i = (↑(n/p^i) : ZMod p) := by
  rw [sparse,val_range,finsetSum_coeff]
  simp only [coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  split
  · rfl
  · rename_i h
    have hi := Nat.lt_pow_self hp.out.one_lt (n := i)
    have hn : n < p^i := by omega
    simp [Nat.div_eq_of_lt hn]

theorem decode_coeff (n i : ℕ) : (decode p n).coeff i = (↑(n/p^i) : ZMod p) := by
  let a := p.digits n
  have h : (fromDigits p a).coeff i = (a.getD i 0 : ZMod p) := by
    by_cases hi : i<a.length
    · rw [fromDigits,ofFn_coeff_eq_val_of_lt _ hi]
      simp [List.getD_eq_getElem?_getD,hi]
    · rw [fromDigits,ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi)]
      simp [List.getD_eq_getElem?_getD,hi]
  change (fromDigits p a).coeff i = _
  rw [h]
  change (↑((p.digits n).getD i 0) : ZMod p) = _
  rw [Nat.getD_digits n i hp.out.two_le,ZMod.natCast_mod]

theorem sparse_val (n : ℕ) : PolynomialCodes.val (sparse p n) = decode p n := by
  ext i
  rw [sparse_coeff,decode_coeff]

section
variable [Primcodable (ZMod p)]

private theorem cast_prim : Primrec (fun n : ℕ => (n : ZMod p)) := by
  have h : Primrec (Nat.rec (0 : ZMod p) (fun _ a => a+1)) :=
    Primrec.nat_rec₁ _ ((Primrec.dom_finite (fun a : ZMod p => a+1)).comp Primrec.snd)
  apply h.of_eq
  intro n
  induction n <;> simp_all

theorem power_prim (b : ℕ) : Primrec (fun n : ℕ => b^n) := by
  have h : Primrec (Nat.rec (1 : ℕ) (fun _ a => a*b)) :=
    Primrec.nat_rec₁ _ (Primrec.nat_mul.comp Primrec.snd (Primrec.const b))
  apply h.of_eq
  intro n
  induction n <;> simp_all [pow_succ]

theorem sparse_prim : Primrec (sparse p) := by
  apply Primrec.list_map (Primrec.list_range.comp Primrec.succ)
  exact Primrec.snd.pair (cast_prim.comp (Primrec.nat_div.comp Primrec.fst
    ((power_prim p).comp Primrec.snd)))

omit [Primcodable (ZMod p)] in
theorem sparse_code_iff (n : ℕ) (a : PolynomialCodes.Code (ZMod p)) :
    code (PolynomialCodes.val a) = n ↔ PolynomialCodes.val a = PolynomialCodes.val (sparse p n) := by
  rw [sparse_val,← code_injective.eq_iff,code_decode]

/-- Equality between the two representations is a primitive recursive
relation, including lists with duplicate exponents or zero coefficients. -/
theorem code_val_prim : PrimrecRel (fun (n : ℕ) (a : PolynomialCodes.Code (ZMod p)) =>
    code (PolynomialCodes.val a) = n) :=
  (PolynomialCodes.equal_prim.comp Primrec.snd (sparse_prim.comp Primrec.fst)).of_eq
    (fun x => (sparse_code_iff x.1 x.2).symm)

end
end Fpt.Encoding
