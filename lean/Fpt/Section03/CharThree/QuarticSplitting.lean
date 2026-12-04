import Fpt.Section03.CharThree.Resolvent
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! The quadratic sign element and a cubic resolvent root inside the splitting
field of the reciprocal quartic. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial

variable {K : Type} [Field K] [CharP K 3]

theorem reciprocal_separable {a : K} (ha : a≠0) : (reciprocalPolynomial a).Separable := by
  have h3 : (3 : K[X])=0 := CharP.cast_eq_zero _ 3
  have h4 : (4 : K[X])=1 := by linear_combination h3
  have hdiff : (reciprocalPolynomial a).derivative=X^3 := by
    simp [reciprocalPolynomial,derivative_pow,map_ofNat,h3,h4]
  rw [separable_def,hdiff]
  have hc : IsCoprime (reciprocalPolynomial a) X := by
    refine ⟨C a⁻¹,-C a⁻¹*(X^3+X^2),?_⟩
    have hmul : C a⁻¹*C a = (1:K[X]) := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
    unfold reciprocalPolynomial
    linear_combination hmul
  exact hc.pow_right

private theorem linear_pairing {a x y z w : K}
    (hf : (X-C x)*(X-C y)*((X-C z)*(X-C w))=reciprocalPolynomial a) :
    (cubicResolvent a).IsRoot (x*y+z*w) := by
  have qm (s t : K) : ((X-C s)*(X-C t)).Monic := (monic_X_sub_C s).mul (monic_X_sub_C t)
  have qd (s t : K) : ((X-C s)*(X-C t)).natDegree=2 := by
    rw [(monic_X_sub_C s).natDegree_mul (monic_X_sub_C t)]; simp
  have hh := quadratic_pairing (qm x y) (qm z w) (qd x y) (qd z w) hf
  have h4 : (4:K)=1 := by linear_combination (CharP.cast_eq_zero K 3)
  simp [Polynomial.mul_coeff_zero,h4] at hh
  apply (cubicResolvent_isRoot a _).2
  linear_combination hh

/-- Difference of two distinct roots of the resolvent generates the
square root of the sign parameter. -/
theorem square_of_resolvent_roots {a u v : K} (hu : (cubicResolvent a).IsRoot u)
    (hv : (cubicResolvent a).IsRoot v) (hne : u≠v) : (u-v)^2=a := by
  have h₁ := (cubicResolvent_isRoot a u).1 hu
  have h₂ := (cubicResolvent_isRoot a v).1 hv
  have h3 : (3:K)=0 := CharP.cast_eq_zero _ 3
  have hc : (u-v)*((u-v)^2-a)=0 := by linear_combination h₁-h₂+(u*v^2-u^2*v)*h3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hne))

/-- The full root field contains the roots corresponding to two distinct
pairings and hence a square root of a. -/
theorem resolvent_roots_and_square_of_split {a : K} (ha : a≠0) (hs : (reciprocalPolynomial a).Splits) :
    (∃ u v : K, (cubicResolvent a).IsRoot u ∧ (cubicResolvent a).IsRoot v ∧ u≠v) ∧ IsSquare a := by
  classical
  let f := reciprocalPolynomial a
  have hc : f.roots.card=4 := hs.natDegree_eq_card_roots.symm.trans (reciprocal_natDegree a)
  obtain ⟨x,y,z,w,hroots⟩ := Multiset.card_eq_four.1 hc
  have hnd := nodup_roots (reciprocal_separable ha)
  change f.roots.Nodup at hnd
  rw [hroots] at hnd
  simp only [Multiset.insert_eq_cons,Multiset.nodup_cons,Multiset.mem_cons,Multiset.mem_singleton,not_or] at hnd
  have hf := hs.eq_prod_roots_of_monic (reciprocal_monic a)
  change f = _ at hf
  rw [hroots] at hf
  simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,
    Multiset.prod_singleton] at hf
  have hxy : (X-C x)*(X-C y)*((X-C z)*(X-C w))=f := by rw [hf]; ring
  have hxz : (X-C x)*(X-C z)*((X-C y)*(X-C w))=f := by rw [hf]; ring
  have h₁ := linear_pairing hxy
  have h₂ := linear_pairing hxz
  have hne : x*y+z*w≠x*z+y*w := by
    have hxw : x≠w := by tauto
    have hyz : y≠z := by tauto
    apply sub_ne_zero.mp
    convert mul_ne_zero (sub_ne_zero.mpr hxw) (sub_ne_zero.mpr hyz) using 1
    ring
  exact ⟨⟨_,_,h₁,h₂,hne⟩,⟨_,by rw [← square_of_resolvent_roots h₁ h₂ hne,pow_two]⟩⟩

end
end Fpt.CharThree
