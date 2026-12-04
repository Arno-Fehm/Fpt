import Fpt.Section01.HeightDepth
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Heights of the two bases and of their polynomial expressions in
Sections 2.5 and 2.6. -/

namespace Fpt
open Polynomial
noncomputable section
variable {k : Type*} [Field k]

@[simp] theorem height_C (c : k) : height (RatFunc.C c) = 0 := (height_eq_zero_iff _).mpr ⟨c,rfl⟩

@[simp] theorem height_add_constant (x : RatFunc k) (c : k) : height (x+RatFunc.C c) = height x := by
  apply le_antisymm
  · simpa using height_add_le x (RatFunc.C c)
  · have h := height_add_le (x+RatFunc.C c) (RatFunc.C (-c))
    rw [height_C,add_zero] at h
    simpa using h

theorem height_neg_eq (x : RatFunc k) : height (-x) = height x := by
  have h (y : RatFunc k) : height (-y) ≤ height y := by
    have h := height_mul_le (RatFunc.C (-1 : k)) y
    rw [height_C,zero_add] at h
    simpa only [map_neg,map_one,neg_one_mul] using h
  exact le_antisymm (h _) (by simpa using h (-x))

theorem height_sub_le (x y : RatFunc k) : height (x-y) ≤ height x+height y := by
  simpa only [sub_eq_add_neg,height_neg_eq] using height_add_le x (-y)

theorem height_aeval_le (f : Polynomial k) (x : RatFunc k) :
    height (aeval x f) ≤ f.natDegree * height x := by
  induction f using Polynomial.recOnHorner with
  | M0 => simp [height_zero]
  | MC f a _ _ ih => simpa using ih
  | MX f hf ih =>
    rw [map_mul,aeval_X,natDegree_mul_X hf,Nat.add_mul,one_mul]
    exact (height_mul_le _ _).trans (Nat.add_le_add_right ih _)

/-- Exact degree of (T^Q-T) evaluated at an arbitrary rational function.
The denominator of the displayed fraction is already reduced. -/
theorem height_g (x : RatFunc k) {Q : ℕ} (hQ : 1<Q) : height (g Q x) = Q*height x := by
  classical
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤Q by omega)
  let A := x.num
  let B := x.denom
  let N := A^(2+e)-A*B^(1+e)
  let T := 2+e
  have hB₀ : B ≠ 0 := x.denom_ne_zero
  have hmon : (B^T).leadingCoeff=1 := (x.monic_denom.pow T).leadingCoeff
  have hcop : IsCoprime N (B^T) := by
    apply IsCoprime.pow_right
    change IsCoprime (A^T-A*B^(1+e)) B
    rw [Nat.add_comm 1 e,pow_succ,← mul_assoc,IsCoprime.sub_mul_right_left_iff]
    exact x.isCoprime_num_denom.pow_left
  have hgcd : gcd N (B^T) = 1 := by
    simpa using normalize_eq_one.mpr ((gcd_isUnit_iff _ _).mpr hcop)
  let φ := algebraMap (Polynomial k) (RatFunc k)
  have hab : φ A / φ B=x := x.num_div_denom
  have hn : g T x = φ N / φ (B^T) := by
    change x^T-x=_
    rw [← hab]
    simp only [N,T,map_sub,map_mul,map_pow,div_pow]
    have hφB : φ B ≠ 0 := RatFunc.algebraMap_ne_zero hB₀
    simp only [pow_add,pow_one]
    field_simp [hφB]
  have hheight : height (g T x) = max N.natDegree (T*B.natDegree) := by
    rw [height,hn]
    simp only [φ,RatFunc.num_div,RatFunc.denom_div _ (pow_ne_zero _ hB₀),hgcd,
      EuclideanDomain.div_one,hmon,inv_one,map_one,one_mul,natDegree_pow]
  apply le_antisymm
  · have h := height_aeval_le ((X:Polynomial k)^T-X) x
    have hdeg : ((X:Polynomial k)^T-X).natDegree=T := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [T]; omega),natDegree_X_pow]
    simpa [g,T,hdeg] using h
  · change T * max A.natDegree B.natDegree ≤ height (g T x)
    rw [hheight]
    by_cases hab' : A.natDegree ≤ B.natDegree
    · rw [max_eq_right hab']
      exact le_max_right _ _
    · have hgt : B.natDegree<A.natDegree := by omega
      have hprod := Nat.mul_lt_mul_of_pos_left hgt (by omega : 0<1+e)
      have hd : (A*B^(1+e)).natDegree < (A^T).natDegree := by
        apply natDegree_mul_le.trans_lt
        rw [natDegree_pow,natDegree_pow]
        change _ < (2+e)*A.natDegree
        nlinarith only [hprod]
      rw [max_eq_left hgt.le]
      have he : N.natDegree = T*A.natDegree := (natDegree_sub_eq_left_of_natDegree_lt hd).trans
        (natDegree_pow ..)
      rw [he]
      exact le_max_left _ _

end
end Fpt
