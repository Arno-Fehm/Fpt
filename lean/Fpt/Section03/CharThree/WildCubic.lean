import Fpt.Section03.General.HenselAt
import Fpt.Section03.CharThree.Resolvent
import Mathlib.FieldTheory.Normal.Basic

/-! The local cubic at a simple zero of the quartic discriminant parameter.
The reciprocal quartic has a unit root over the completion; in any discretely
valued extension containing a cubic resolvent root the ramification index is
divisible by three. -/

namespace Fpt.CharThree
noncomputable section
open Polynomial CompletedPlace

variable {k : Type} [Field k]

def primePlace {P : k[X]} (hp : Irreducible P) : FinitePlace k :=
  ⟨Ideal.span {P},(Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime,
    mt Ideal.span_singleton_eq_bot.mp hp.ne_zero⟩

theorem value_of_simple_prime {P a : k[X]} (hp : Irreducible P) (hd : P∣a) (hs : ¬P^2∣a) :
    Valued.v (polynomialMap (some (primePlace hp)) a)=WithZero.exp (-1 : ℤ) := by
  let ν := primePlace hp
  obtain ⟨t,ht⟩ := hd
  have ht' : ¬P∣t := by
    rintro ⟨r,hr⟩
    exact hs ⟨r,by rw [ht,hr]; ring⟩
  have hunit : ν.intValuation t=1 := ν.intValuation_eq_one_iff.mpr (by
    change t∉Ideal.span {P}
    simpa [Ideal.mem_span_singleton] using ht')
  change Valued.v (inclusion (some ν) (algebraMap k[X] (RatFunc k) a))=_
  rw [value_inclusion]
  change ν.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) a)=_
  rw [ν.valuation_of_algebraMap,ht,map_mul,hunit,mul_one]
  exact ν.intValuation_singleton hp.ne_zero rfl

/-- The simple residual quartic root at −1 lifts to a unit in the completion. -/
theorem reciprocal_unit_root (ν : FinitePlace k) (a : k[X])
    (ha : Ideal.Quotient.mk ν.asIdeal a=0) :
    ∃ z : FieldAt (some ν : Place k), Valued.v z=1 ∧
      (reciprocalPolynomial (polynomialMap (some ν) a)).IsRoot z ∧
      Valued.v (z+1)=Valued.v (polynomialMap (some ν) a) := by
  let ρ := Ideal.Quotient.mk ν.asIdeal
  let J := polynomialMap (some ν : Place k)
  let f := reciprocalPolynomial a
  have he : f.eval (-1)=a := by simp [f,reciprocalPolynomial]; norm_num
  have he' : f.derivative.eval (-1)= -1 := by
    simp only [f,reciprocalPolynomial,derivative_add,derivative_X_pow,derivative_C,add_zero,
      eval_add,eval_mul,eval_C,eval_pow,eval_X]
    norm_num
  have hd : ρ (f.derivative.eval (-1))≠0 := by rw [he',map_neg,map_one]; simp
  obtain ⟨z,hz,hnear⟩ := finite_hensel ν f (reciprocal_monic a) (-1) (he ▸ ha) hd
  have hnear' : Valued.v (z+1)<1 := by simpa using hnear
  let v : Valuation (FieldAt (some ν : Place k)) Γ := Valued.v
  have hzunit : v z=1 := by
    have hle : v (z+1)<v (-1) := by simpa using hnear'
    simpa using v.map_add_eq_of_lt_right hle
  have hrow : z^4+z^3+J a=0 := by
    simpa only [J,f,reciprocalPolynomial,eval₂_add,eval₂_pow,eval₂_X,eval₂_C] using hz
  have hprod : z^3*(z+1) = -J a := by linear_combination hrow
  refine ⟨z,hzunit,?_,?_⟩
  · simpa [IsRoot.def,reciprocalPolynomial] using hrow
  · have e := congrArg v hprod
    simpa [hzunit] using e

/-- In the multiplicative normalization this is the one-third slope of the
cubic. It holds in every valued field containing the roots. -/
theorem resolvent_root_value {K Γ' : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ']
    (v : Valuation K Γ') {a z : K} (ha : v a<1) (hz : (cubicResolvent a).IsRoot z) :
    (v z)^3 = v a := by
  have h := congrArg v ((cubicResolvent_isRoot ..).mp hz)
  rw [map_pow,map_mul] at h
  have hsmall : v z<1 := by
    by_contra! hl
    have hsum : v (z+1)≤v z := (v.map_add ..).trans (by rw [map_one,max_eq_left hl])
    have hlt : v a*v (z+1)<v z := calc
      v a*v (z+1) ≤ v a*v z := mul_le_mul_of_nonneg_left hsum zero_le
      _ < 1*v z := mul_lt_mul_of_pos_right ha (zero_lt_one.trans_le hl)
      _ = v z := one_mul _
    exact hlt.not_ge (h ▸ le_self_pow₀ hl (by decide : 3≠0))
  have hone : v (z+1)=1 :=
    (v.map_add_eq_of_lt_right (by rwa [map_one])).trans v.map_one
  simpa [hone] using h

theorem ramification_three_of_resolvent_root {K : Type*} [Field K]
    (v : Valuation K Γ) {a z : K} {e : ℕ} (he : 0<e)
    (ha : v a=WithZero.exp (-(e:ℤ))) (hz : (cubicResolvent a).IsRoot z) : 3∣e := by
  have hv := resolvent_root_value v (by rw [ha,WithZero.exp_lt_one_iff]; omega) hz
  have hn : v z≠0 := by
    intro h
    rw [h,zero_pow (by decide),ha] at hv
    exact WithZero.exp_ne_zero hv.symm
  rw [← WithZero.exp_log hn,← WithZero.exp_nsmul,ha,WithZero.exp_inj,nsmul_eq_mul] at hv
  omega

/-- At the completed simple prime the local resolvent is irreducible. -/
theorem local_resolvent_irreducible {P a : k[X]} (hp : Irreducible P)
    (hd : P∣a) (hs : ¬P^2∣a) :
    Irreducible (cubicResolvent (polynomialMap (some (primePlace hp)) a)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [cubicResolvent_degree]; decide)
  intro z hz
  have he := ramification_three_of_resolvent_root Valued.v (e:=1) (by decide)
    (value_of_simple_prime hp hd hs) hz
  exact (by decide : ¬3∣1) he

/-- The three nonzero geometric two-torsion coordinates are conjugate
over the completed field. In the Weierstrass model their negatives are
the roots of this cubic resolvent. -/
theorem local_resolvent_conjugacy {P a : k[X]} (hp : Irreducible P) (hd : P∣a) (hs : ¬P^2∣a)
    {L : Type*} [Field L] [Algebra (FieldAt (some (primePlace hp) : Place k)) L]
    [Normal (FieldAt (some (primePlace hp) : Place k)) L] {x y : L}
    (hx : aeval x (cubicResolvent (polynomialMap (some (primePlace hp)) a))=0)
    (hy : aeval y (cubicResolvent (polynomialMap (some (primePlace hp)) a))=0) :
    ∃ σ : L ≃ₐ[FieldAt (some (primePlace hp) : Place k)] L, σ x=y := by
  let K := FieldAt (some (primePlace hp) : Place k)
  let f := cubicResolvent (polynomialMap (some (primePlace hp)) a)
  have he : f=minpoly K y := minpoly.eq_of_irreducible_of_monic
    (local_resolvent_irreducible hp hd hs) hy (cubicResolvent_monic _)
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (R:=K) y)
  rwa [←he]

/-- For any normalized valuation in a splitting field, the relative
ramification index above this prime is a multiple of three. -/
theorem wild_index {K : Type*} [Field K] {P a : k[X]} (hp : Irreducible P)
    (i : FieldAt (some (primePlace hp) : Place k) →+* K) (v : Valuation K Γ)
    {e : ℕ} (he : 0<e) (hd : P∣a) (hs : ¬P^2∣a)
    (hrestrict : ∀ x, v (i x)=(Valued.v x)^e)
    {z : K} (hz : (cubicResolvent (i (polynomialMap (some (primePlace hp)) a))).IsRoot z) :
    3∣e := by
  apply ramification_three_of_resolvent_root v he _ hz
  rw [hrestrict,value_of_simple_prime hp hd hs,← WithZero.exp_nsmul,nsmul_eq_mul]
  congr 1
  ring

end
end Fpt.CharThree
