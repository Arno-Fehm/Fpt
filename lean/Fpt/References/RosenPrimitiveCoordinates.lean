import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! The elementary point-count estimate needed to turn a Frobenius-twisted
geometric point into a prime of the same degree as its field of definition.
An element that generates a proper subfield has degree at most half the
full degree. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial
open scoped IntermediateField

def exceptionalCoordinates (E : Type*) [Field E] (q n : ℕ) : Finset E := by
  classical
  exact (Finset.range (n/2+1)).biUnion fun d => ((X^(q^d)-X : E[X]).roots.toFinset)

theorem exceptionalCoordinates_bound (E : Type*) [Field E] {q n : ℕ} (hq : 0<q) :
    (exceptionalCoordinates E q n).card ≤ (n/2+1)*q^(n/2) := by
  classical
  apply le_trans (Finset.card_biUnion_le ..)
  calc
    (∑ d ∈ Finset.range (n/2+1), ((X^(q^d)-X : E[X]).roots.toFinset).card) ≤
        ∑ _d ∈ Finset.range (n/2+1), q^(n/2) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' : d≤n/2 := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hd
      have le : (X^(q^d)-X : E[X]).natDegree≤q^d := le_trans (natDegree_sub_le ..) (by
        rw [natDegree_X_pow,natDegree_X]
        exact max_le le_rfl (Nat.one_le_pow d q hq))
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        (le.trans (Nat.pow_le_pow_right hq hd')))
    _ = _ := by simp

theorem nonprimitive_coordinate {k E : Type*} [Field k] [Field E] [Finite k] [Finite E] [Algebra k E]
    (x : E) (h : (minpoly k x).natDegree ≠ Module.finrank k E) :
    x ∈ exceptionalCoordinates E (Nat.card k) (Module.finrank k E) := by
  classical
  let := Fintype.ofFinite k
  let L := k⟮x⟯
  let := Fintype.ofFinite L
  let m := Module.finrank k L
  have hm : m=(minpoly k x).natDegree := IntermediateField.adjoin.finrank (IsIntegral.of_finite k x)
  have mult : m * Module.finrank L E = Module.finrank k E := Module.finrank_mul_finrank k L E
  have mpos : 0<m := Module.finrank_pos
  have rpos : 0<Module.finrank L E := Module.finrank_pos
  have r2 : 2≤Module.finrank L E := by
    by_contra! low
    have eq : Module.finrank L E=1 := by omega
    rw [eq,mul_one] at mult
    exact h (hm.symm.trans mult)
  have small : m ≤ Module.finrank k E / 2 :=
    Nat.le_div_iff_mul_le (by decide) |>.mpr (mult ▸ Nat.mul_le_mul_left m r2)
  let z : L := ⟨x,IntermediateField.mem_adjoin_simple_self k x⟩
  have qcard : Nat.card k ^ m=Fintype.card L := by
    rw [Module.card_eq_pow_finrank (K:=k),Nat.card_eq_fintype_card]
  have fixed : x^(Nat.card k^m)=x := by
    have v : L.val z=x := rfl
    rw [qcard,←v,←map_pow,FiniteField.pow_card]
  have q : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have qpow : 1 < Nat.card k^m := Nat.one_lt_pow mpos.ne' q
  have dn : (X^(Nat.card k^m)-X : E[X])≠0 := fun eq => by
    have deg := congrArg natDegree (sub_eq_zero.mp eq)
    simp only [natDegree_X_pow,natDegree_X] at deg
    omega
  apply Finset.mem_biUnion.mpr
  refine ⟨m,Finset.mem_range.mpr (Nat.lt_succ_of_le small),?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots dn).mpr
  simpa [IsRoot.def,sub_eq_zero] using fixed

end
end Fpt.Rosen
