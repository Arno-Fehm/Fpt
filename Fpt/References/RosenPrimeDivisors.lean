import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! The completely split part of prime selection over a rational function
field. Schur's specialization argument supplies monic irreducible prime
divisors of polynomial values away from any prescribed finite set. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial

/-- A nonconstant polynomial in an auxiliary variable has a root modulo
a monic irreducible prime away from any prescribed bad reduction
polynomial. Here both variables range over the actual ring `k[T]`. -/
theorem root_mod_prime_avoiding {k : Type*} [Field k] [Finite k]
    (f : Polynomial (Polynomial k)) (nonconstant : 0<f.natDegree)
    (bad : Polynomial k) (hb : bad≠0) :
    ∃ P : Polynomial k, P.Monic ∧ Irreducible P ∧ ¬P∣bad ∧ ∃ u : Polynomial k, P∣f.eval u := by
  classical
  let := Fintype.ofFinite k
  obtain ⟨r,hr⟩ : ∃ r : Polynomial k, f.eval r≠0 := by
    by_contra! h
    have e : f=0 := Polynomial.funext (fun x => by simp [h])
    simp [e] at nonconstant
  let c := f.eval r
  let line (t : Polynomial k) := r+(c*bad)*t
  have cc : c*bad≠0 := mul_ne_zero hr hb
  have inj : Function.Injective line := fun _ _ h => mul_left_cancel₀ cc (add_left_cancel h)
  let B := ∏ a : k, (f-C (c*C a))
  have bz : B≠0 := Finset.prod_ne_zero_iff.mpr (fun a _ => sub_ne_zero.mpr fun h => by
    rw [h,natDegree_C] at nonconstant
    exact (Nat.lt_irrefl 0 nonconstant))
  obtain ⟨y,⟨t,eq⟩,avoid⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset B.roots.toFinset
  have diff (a : k) : f.eval y≠c*C a := by
    intro he
    apply avoid
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots bz).mpr
    change B.eval y=0
    simp only [B,eval_prod,eval_sub,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (sub_eq_zero.mpr he)
  obtain ⟨w,hw⟩ := sub_dvd_eval_sub y r f
  have yy : y-r=c*bad*t := by rw [←eq]; simp [line]
  let q := 1+bad*t*w
  have ev : f.eval y=c*q := by
    rw [yy] at hw
    change f.eval y-c=c*bad*t*w at hw
    unfold q
    linear_combination hw
  have qu : ¬IsUnit q := by
    rintro hu
    obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp hu
    exact diff a (by rw [ha,ev])
  obtain ⟨P,hm,hi,hP⟩ := Polynomial.exists_monic_irreducible_factor q qu
  have good : ¬P∣bad := by
    intro hp
    have d : P∣bad*t*w := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp _) _
    have one : P∣(1 : Polynomial k) := by
      simpa only [q,add_sub_cancel_right] using dvd_sub hP d
    exact hi.not_isUnit (isUnit_iff_dvd_one.mpr one)
  exact ⟨P,hm,hi,good,y,ev ▸ dvd_mul_of_dvd_right hP c⟩

end
end Fpt.Rosen
