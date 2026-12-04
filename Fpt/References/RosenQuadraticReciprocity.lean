import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-! Polynomial quadratic reciprocity (Rosen, Theorem 3.3), in the even-degree
case needed in the common quadratic twist construction. The argument identifies
a polynomial residue norm with a resultant and uses the symmetry of resultants. -/
namespace Fpt.Rosen
open Polynomial
noncomputable section

/-- The norm detects squares in a finite extension of finite fields of odd characteristic. -/
theorem isSquare_norm_iff {k L : Type*} [Field k] [Field L] [Algebra k L]
    [Finite k] [Finite L] (hk : ringChar k ≠ 2) (x : L) :
    IsSquare (Algebra.norm k x) ↔ IsSquare x := by
  classical
  let := Fintype.ofFinite k
  let := Fintype.ofFinite L
  let : CharP L (ringChar k) := charP_of_injective_algebraMap (algebraMap k L).injective _
  have hL : ringChar L ≠ 2 := (ringChar.eq L (ringChar k)) ▸ hk
  by_cases hx : x=0
  · simp [hx]
  rw [FiniteField.isSquare_iff hk (Algebra.norm_ne_zero_iff.mpr hx),FiniteField.isSquare_iff hL hx]
  have hdiv : (Fintype.card k-1) ∣ (Fintype.card L-1) := by
    rw [Module.card_eq_pow_finrank (K := k) (V := L)]
    apply Nat.sub_one_dvd_pow_sub_one
  let e := (Fintype.card L-1)/(Fintype.card k-1)
  have he : e*(Fintype.card k-1) = Fintype.card L-1 := Nat.div_mul_cancel hdiv
  have ha := FiniteField.odd_card_of_char_ne_two hk
  have hb := FiniteField.odd_card_of_char_ne_two hL
  have hak : 2*(Fintype.card k/2) = Fintype.card k-1 := by omega
  have hbL : 2*(Fintype.card L/2) = Fintype.card L-1 := by omega
  rw [← hak,← hbL] at he
  have he' : e*(Fintype.card k/2) = Fintype.card L/2 := by nlinarith only [he]
  have hmap := FiniteField.algebraMap_norm_eq_pow (K := k) (x := x)
  rw [← Fintype.card_eq_nat_card,← Fintype.card_eq_nat_card] at hmap
  change algebraMap k L (Algebra.norm k x) = x^e at hmap
  rw [← (algebraMap k L).injective.eq_iff,map_pow,map_one,hmap,← pow_mul,he']

/-- The norm of Q modulo the monic prime P equals Res(P,Q). -/
theorem norm_mk_eq_resultant {k : Type*} [Field k] [PerfectField k]
    {P : k[X]} [hP : Fact (Irreducible P)] (hm : P.Monic) (Q : k[X]) :
    Algebra.norm k (AdjoinRoot.mk P Q) = resultant P Q := by
  classical
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hm.ne_zero).finite
  let E := AlgebraicClosure k
  let j := algebraMap k E
  let e := AdjoinRoot.equiv E k P hm.ne_zero
  have hr : (P.aroots E).Nodup := nodup_roots (PerfectField.separable_of_irreducible hP.out).map
  apply j.injective
  rw [Algebra.norm_eq_prod_embeddings,← resultant_map_map]
  have hres := resultant_eq_prod_eval (P.map j) (Q.map j) Q.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective j.injective, (hm.map j).leadingCoeff, one_pow, one_mul] at hres
  rw [hres]
  calc
    _ = ∏ a : {x // x ∈ P.aroots E}, (Q.map j).eval (a : E) := by
      apply Fintype.prod_equiv e
      intro σ
      change σ (AdjoinRoot.mk P Q) = (Q.map j).eval (σ (AdjoinRoot.root P))
      rw [← AdjoinRoot.aeval_eq,← aeval_algHom_apply,aeval_def,eval_map]
    _ = ∏ a ∈ (P.aroots E).toFinset, (Q.map j).eval a :=
      Finset.prod_mem_multiset _ _ _ (fun _ => rfl)
    _ = _ := by
      change (((P.aroots E).toFinset.val).map (Q.map j).eval).prod = _
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hr]

/-- For monic primes, with either degree even, Q is a square modulo P
if and only if P is a square modulo Q. Distinctness is unnecessary here
since zero is a square. -/
theorem polynomial_quadratic_reciprocity {k : Type*} [Field k] [Finite k]
    (hk : ringChar k ≠ 2) {P Q : k[X]} [Fact (Irreducible P)] [Fact (Irreducible Q)]
    (hP : P.Monic) (hQ : Q.Monic) (he : Even (P.natDegree*Q.natDegree)) :
    IsSquare (AdjoinRoot.mk P Q) ↔ IsSquare (AdjoinRoot.mk Q P) := by
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Module.Finite k (AdjoinRoot Q) := (AdjoinRoot.powerBasis hQ.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite k
  have : Finite (AdjoinRoot Q) := Module.finite_of_finite k
  rw [← isSquare_norm_iff (k:=k) hk, ← isSquare_norm_iff (k:=k) (L:=AdjoinRoot Q) hk,
    norm_mk_eq_resultant hP,norm_mk_eq_resultant hQ,
    resultant_comm P Q, he.neg_one_pow,one_mul]

end
end Fpt.Rosen
