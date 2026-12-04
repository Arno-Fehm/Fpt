import Fpt.Section03.CharThree.Formula
import Fpt.Section03.CharThree.ResiduePoints
import Fpt.Section03.General.HenselAt
import Mathlib.Tactic.ComputeDegree

/-! Affine points with nonzero ordinate on the twisted quartic at every finite
place. Places above a zero of c⁹−c use the simple root at 1, including every
place with at most sixteen elements in its residue field. -/

namespace Fpt.CharThree
noncomputable section
open Polynomial CompletedPlace

def NonzeroAffinePoint {K : Type*} [Field K] (m l : K) : Prop :=
  ∃ x y : K, y ≠ 0 ∧ y^2=m*quartic l x

theorem first_local_point {K : Type*} [Field K] (l : K) : NonzeroAffinePoint 1 l :=
  ⟨0,1,one_ne_zero,by simp [quartic]⟩

private theorem small_frobenius {K : Type*} [Field K] [Fintype K] [CharP K 3]
    (hq : Fintype.card K ≤ 16) (a : K) : a^9=a := by
  obtain ⟨n,_,hc⟩ := FiniteField.card K 3
  have hn : (n:ℕ)<3 := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0<3) h
    omega
  have hcases : (n:ℕ)=1 ∨ (n:ℕ)=2 := by have := n.pos; omega
  rcases hcases with h|h
  · have e : a^3=a := by simpa [hc,h] using FiniteField.pow_card a
    calc a^9 = (a^3)^3 := by rw [← pow_mul]
         _ = a := by rw [e,e]
  · simpa [hc,h] using FiniteField.pow_card a

private theorem point_at_zero {k : Type} [Field k] [CharP k 3] (ν : FinitePlace k)
    (c₀ w : k[X]) (hc : c₀≠0) (hG : G c₀≠0)
    (hr : Ideal.Quotient.mk ν.asIdeal (G c₀)=0) :
    NonzeroAffinePoint (polynomialMap (some ν) c₀)
      (polynomialMap (some ν) (lambda (G c₀) w)) := by
  let L := k[X] ⧸ ν.asIdeal
  let : Field L := Ideal.Quotient.field ν.asIdeal
  let : CharP L 3 := ((algebraMap k L).charP_iff_charP 3).mp inferInstance
  let ρ : k[X] →+* L := Ideal.Quotient.mk ν.asIdeal
  let J := polynomialMap (some ν : Place k)
  let l := lambda (G c₀) w
  let a := A l
  let t := c₀*(G c₀)^2
  have hr' : ρ (G c₀)=0 := hr
  have hA : ρ a=1 := by simp [a,A,l,lambda,hr']
  have ht : ρ t=0 := by simp [t,hr']
  let f : Polynomial k[X] := X^4 + (C (a^2)*X + C (a^3*(1-t)))
  have hf : f.Monic := by
    apply monic_X_pow_add
    compute_degree
    decide
  have h3 : (3:L)=0 := CharP.cast_eq_zero _ 3
  have hres : ρ (f.eval 1)=0 := by
    simp [f,hA,ht]
    linear_combination h3
  have hder : ρ (f.derivative.eval 1)≠0 := by
    have df : f.derivative=C (4 : k[X])*X^3+C (a^2) := by
      simp only [f,derivative_add,derivative_X_pow,derivative_C,derivative_mul,derivative_X,
        zero_mul,zero_add,mul_one,add_zero]
      rfl
    rw [df,eval_add,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,eval_C,
      map_add,map_ofNat,map_pow,hA,one_pow]
    intro e
    apply one_ne_zero (α := L)
    linear_combination 2*h3-e
  obtain ⟨z,hz,_⟩ := finite_hensel ν f hf 1 hres hder
  have hz' : z^4+(J a)^2*z+(J a)^3*(1-J t)=0 := by
    simp only [f,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X] at hz
    simpa only [J,map_pow,map_mul,map_sub,map_one,add_assoc] using hz
  have hi := polynomialMap_injective (some ν : Place k)
  have ha : a≠0 := by intro e; simp [e] at hA
  have ha' : J a≠0 := by intro e; exact ha (hi (e.trans J.map_zero.symm))
  have hc' : J c₀≠0 := by intro e; exact hc (hi (e.trans J.map_zero.symm))
  have hg' : J (G c₀)≠0 := by intro e; exact hG (hi (e.trans J.map_zero.symm))
  have hquart : quartic (J l) (z/J a)=J t := by
    have hm : A (J l)=J a := by simp [a,A]
    unfold quartic
    rw [hm]
    field_simp [ha']
    linear_combination hz'
  refine ⟨z/J a,J c₀*J (G c₀),mul_ne_zero hc' hg',?_⟩
  change _=J c₀*quartic (J l) (z/J a)
  rw [hquart]
  simp [t]
  ring

private theorem point_by_count {k : Type} [Field k] [Finite k] [CharP k 3] (ν : FinitePlace k)
    (c₀ w : k[X]) (hr : Ideal.Quotient.mk ν.asIdeal (G c₀)≠0) :
    NonzeroAffinePoint (polynomialMap (some ν) c₀)
      (polynomialMap (some ν) (lambda (G c₀) w)) := by
  classical
  let L := k[X] ⧸ ν.asIdeal
  let : Field L := Ideal.Quotient.field ν.asIdeal
  let : Finite L := finite_residue ν
  let : Fintype L := Fintype.ofFinite L
  let : CharP L 3 := ((algebraMap k L).charP_iff_charP 3).mp inferInstance
  let ρ : k[X] →+* L := Ideal.Quotient.mk ν.asIdeal
  let J := polynomialMap (some ν : Place k)
  let l := lambda (G c₀) w
  have hr' : ρ (G c₀)≠0 := hr
  have hq : 16<Fintype.card L := by
    by_contra! he
    apply hr'
    simpa [G] using sub_eq_zero.mpr (small_frobenius he (ρ c₀))
  have hc : ρ c₀≠0 := by
    intro e
    exact hr' (by simp [G,e])
  obtain ⟨x,y,hy,hpoint⟩ := exists_unit_square_quartic hq (ρ c₀) (ρ (A l)) hc
  obtain ⟨r,hrx⟩ := Ideal.Quotient.mk_surjective (I:=ν.asIdeal) x
  obtain ⟨s,hsy⟩ := Ideal.Quotient.mk_surjective (I:=ν.asIdeal) y
  change ρ r=x at hrx
  change ρ s=y at hsy
  let D := c₀*quartic l r
  have hD : ρ D=y^2 := by simpa [D,quartic,A,hrx] using hpoint.symm
  let f : Polynomial k[X] := X^2-C D
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hres : ρ (f.eval s)=0 := by simp [f,hsy,hD]
  have hder : ρ (f.derivative.eval s)≠0 := by
    have h2 : (2:L)≠0 := by
      intro e
      apply one_ne_zero (α:=L)
      linear_combination (CharP.cast_eq_zero L 3)-e
    have df : f.derivative=C (2 : k[X])*X := by
      simp only [f,derivative_sub,derivative_C,sub_zero,derivative_X_pow,
        show 2-1=1 by decide,pow_one,Nat.cast_ofNat]
    rw [df,eval_mul,eval_C,eval_X,map_mul,map_ofNat,hsy]
    exact mul_ne_zero h2 hy
  obtain ⟨v,hv,_⟩ := finite_hensel ν f hf s hres hder
  have hv' : v^2=J D := sub_eq_zero.mp (by simpa [f,J] using hv)
  have hd : D≠0 := by
    intro e
    exact pow_ne_zero 2 hy (hD.symm.trans (by simp [e]))
  have hJ : J D≠0 := by
    intro e
    exact hd (polynomialMap_injective (some ν : Place k) (e.trans J.map_zero.symm))
  refine ⟨J r,v,fun e => hJ (by simp [← hv',e]),?_⟩
  simpa [D,quartic,A,J] using hv'

theorem finite_local_point {k : Type} [Field k] [Finite k] [CharP k 3] (ν : FinitePlace k)
    (c₀ w : k[X]) (hc : c₀≠0) (hG : G c₀≠0) :
    NonzeroAffinePoint (polynomialMap (some ν) c₀)
      (polynomialMap (some ν) (lambda (G c₀) w)) := by
  by_cases hr : Ideal.Quotient.mk ν.asIdeal (G c₀)=0
  · exact point_at_zero ν c₀ w hc hG hr
  · exact point_by_count ν c₀ w hr

end
end Fpt.CharThree
