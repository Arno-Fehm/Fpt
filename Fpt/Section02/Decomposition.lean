import Fpt.Section02.Encoding
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Uniqueness of the monic-basis decomposition in the evaluation predicate.
The largest degree cannot cancel, because its residue modulo the degree
of the basis parameter specifies a unique summand. -/
namespace Fpt.Encoding
open Polynomial
noncomputable section
variable {k : Type*} [Field k]

theorem decomposition_injective (h : Polynomial k) (hD : 0 < h.natDegree) :
    Function.Injective (fun a : Fin h.natDegree → Polynomial k =>
      ∑ j : Fin h.natDegree, X^(j:ℕ)*(a j).comp h) := by
  classical
  intro a b he
  let c := fun j => a j-b j
  let t := fun j : Fin h.natDegree => X^(j:ℕ)*(c j).comp h
  have hsum : ∑ j,t j=0 := by
    simpa only [t,c,sub_comp,mul_sub,Finset.sum_sub_distrib] using sub_eq_zero.mpr he
  have hnc : h ≠ C (h.coeff 0) := fun heq => by
    have := congrArg natDegree heq
    simp only [natDegree_C] at this
    omega
  have hcomp (j) (hj : c j ≠ 0) : (c j).comp h ≠ 0 := by
    rw [ne_eq,comp_eq_zero_iff]
    exact fun he => he.elim hj (fun h' => hnc h'.2)
  have hn (j) (hj : c j≠0) : t j≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (hcomp j hj)
  have hdeg (j) (hj : c j≠0) : (t j).natDegree=(j:ℕ)+(c j).natDegree*h.natDegree := by
    rw [show t j=X^(j:ℕ)*(c j).comp h from rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) (hcomp j hj),
      natDegree_X_pow,natDegree_comp]
  have hres (j) (hj : c j≠0) : (t j).natDegree % h.natDegree = j := by
    rw [hdeg j hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  funext i
  by_contra hne
  let S := Finset.univ.filter (fun j => c j≠0)
  have hmem (j) : j∈S ↔ c j≠0 := by simp [S]
  have hneS : S.Nonempty := ⟨i,(hmem i).mpr (sub_ne_zero.mpr hne)⟩
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun j => (t j).natDegree) hneS
  let d := (t j).natDegree
  have hcoeff (i) (hij : i≠j) : (t i).coeff d=0 := by
    by_cases hi : i∈S
    · apply coeff_eq_zero_of_natDegree_lt
      apply lt_of_le_of_ne (hmax i hi)
      intro heq
      apply hij
      apply Fin.ext
      simpa only [hres i ((hmem i).mp hi),hres j ((hmem j).mp hj)] using
        congrArg (fun n : ℕ => n % h.natDegree) heq
    · have hz := Classical.not_not.mp (mt (hmem i).mpr hi)
      simp [t,hz]
  have hall := congrArg (fun f : Polynomial k => f.coeff d) hsum
  simp only [finsetSum_coeff,coeff_zero] at hall
  rw [Finset.sum_eq_single j (fun i _ hij => hcoeff i hij) (by simp)] at hall
  exact (leadingCoeff_ne_zero.mpr (hn j ((hmem j).mp hj))) hall

theorem exists_unique_decomposition (h : Polynomial k) (hm : h.Monic) (hD : 0<h.natDegree)
    (f : Polynomial k) : ∃! a : Fin h.natDegree → Polynomial k,
      f=∑ j : Fin h.natDegree, X^(j:ℕ)*(a j).comp h := by
  obtain ⟨a,ha⟩ := exists_decomposition h hm hD f
  exact ⟨a,ha,fun b hb => decomposition_injective h hD (hb.symm.trans ha)⟩

end
end Fpt.Encoding
