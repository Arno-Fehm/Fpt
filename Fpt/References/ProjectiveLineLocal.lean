import Fpt.References.ProjectiveLinePlaces

/-! Evaluation at a geometric point and the normalized valuation of its
underlying closed point. All Artin–Schreier witnesses remain in the original
rational function field. -/
namespace Fpt
open Polynomial
open scoped Classical
noncomputable section

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]

def geometricPrime (t : L) : IsDedekindDomain.HeightOneSpectrum (Polynomial k) :=
  let h := minpoly.irreducible ((Algebra.IsAlgebraic.isAlgebraic t).isIntegral (K := k))
  ⟨Ideal.span {minpoly k t}, (Ideal.span_singleton_prime h.ne_zero).mpr h.prime,
    mt Ideal.span_singleton_eq_bot.mp h.ne_zero⟩

def geometricPlace (t : L) : Place k := some (geometricPrime t)

theorem geometricPlace_algebraMap (t : L) (f : Polynomial k) :
    (geometricPlace t : Place k).val (algebraMap (Polynomial k) (RatFunc k) f) =
      (geometricPrime t).intValuation f := (geometricPrime t).valuation_of_algebraMap f

theorem geometricPlace_unit (t : L) {f : Polynomial k} (h : aeval t f ≠ 0) :
    (geometricPlace t : Place k).val (algebraMap (Polynomial k) (RatFunc k) f) = 1 := by
  rw [geometricPlace_algebraMap]
  apply IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr
  simpa [geometricPrime, Ideal.mem_span_singleton, minpoly.dvd_iff] using h

theorem geometricPlace_simple (t : L) {f : Polynomial k} (h : aeval t f = 0)
    (hd : aeval t f.derivative ≠ 0) :
    (geometricPlace t : Place k).val (algebraMap (Polynomial k) (RatFunc k) f) =
      WithZero.exp (-1 : ℤ) := by
  let v := geometricPrime (k := k) t
  have hmin := minpoly.irreducible ((Algebra.IsAlgebraic.isAlgebraic t).isIntegral (K := k))
  obtain ⟨g,hg⟩ := minpoly.dvd k t h
  have hgu : aeval t g ≠ 0 := by
    intro hz
    apply hd
    simp [hg,derivative_mul,hz,minpoly.aeval]
  rw [hg,map_mul,map_mul,geometricPlace_unit t hgu,mul_one,geometricPlace_algebraMap]
  exact v.intValuation_singleton hmin.ne_zero rfl

theorem geometricPlace_regular (t : L) {u : RatFunc k} (hB : aeval t u.denom ≠ 0) :
    (geometricPlace t : Place k).Regular u := by
  unfold Place.Regular
  conv_lhs => rw [← u.num_div_denom]
  rw [map_div₀,geometricPlace_unit t hB,div_one,geometricPlace_algebraMap]
  exact (geometricPrime t).intValuation_le_one _

theorem geometricPlace_diff_unit (t : L) {u v : RatFunc k} (hu : aeval t u.denom ≠ 0)
    (hv : aeval t v.denom ≠ 0) (hcross : aeval t (u.num*v.denom - v.num*u.denom) ≠ 0) :
    (geometricPlace t : Place k).val (u-v) = 1 := by
  let e := algebraMap (Polynomial k) (RatFunc k)
  have hr : u-v = e (u.num*v.denom-v.num*u.denom) / (e u.denom*e v.denom) := by
    rw [map_sub,map_mul,map_mul,mul_comm (e v.num) (e u.denom),← div_sub_div _ _ (RatFunc.algebraMap_ne_zero u.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero v.denom_ne_zero)]
    rw [RatFunc.num_div_denom,RatFunc.num_div_denom]
  rw [hr,map_div₀,map_mul,geometricPlace_unit t hu,geometricPlace_unit t hv,
    geometricPlace_unit t hcross,one_mul,div_one]

omit [Algebra.IsAlgebraic k L] in
theorem gNumerator_derivative_at {p Q : ℕ} [CharP k p] (hQ : (Q : Polynomial k) = 0)
    (t : L) {A B : Polynomial k} (hr : aeval t (gNumerator A B Q) = 0)
    (hB : aeval t B ≠ 0) (hW : aeval t (ProjectiveLine.wronskian A B) ≠ 0) :
    aeval t (gNumerator A B Q).derivative ≠ 0 := by
  have hA' : (A^Q).derivative = 0 := by simp [derivative_pow,hQ]
  have hB' : (B^Q).derivative = 0 := by simp [derivative_pow,hQ]
  simp only [gNumerator, map_sub, map_mul, map_pow] at hr
  simp only [ProjectiveLine.wronskian, map_sub, map_mul] at hW
  simp only [gNumerator, map_sub, derivative_mul,hA',hB',zero_mul,mul_zero,zero_add,add_zero,
    map_mul,map_pow]
  intro he
  apply (mul_ne_zero (pow_ne_zero Q hB) hW)
  linear_combination aeval t B.derivative * hr - aeval t B * he

theorem geometricPlace_asH0_le {p Q : ℕ} [CharP k p] (hQ : (Q : Polynomial k) = 0)
    (t : L) {u : RatFunc k} (hB : aeval t u.denom ≠ 0)
    (hW : aeval t (ProjectiveLine.wronskian u.num u.denom) ≠ 0) :
    (geometricPlace t : Place k).val (asH0 Q u) ≤ WithZero.exp (1 : ℤ) := by
  have hg := g_eq_from_fraction u.num u.denom Q u.denom_ne_zero
  rw [RatFunc.num_div_denom] at hg
  rw [asH0,one_div,map_inv₀,hg,map_div₀,map_pow,geometricPlace_unit t hB,one_pow,div_one]
  by_cases hd : aeval t (gNumerator u.num u.denom Q) = 0
  · rw [geometricPlace_simple t hd (gNumerator_derivative_at hQ t hd hB hW)]
    simp
  · rw [geometricPlace_unit t hd]
    simp

/-- If an Artin–Schreier difference has at most a simple pole, it is regular. -/
theorem asEquivalent_regular_of_le {p : ℕ} (hp : 1 < p) {P : Place k}
    {a b : RatFunc k} (he : asEquivalent p a b)
    (hle : P.val (a-b) ≤ WithZero.exp (1 : ℤ)) : P.Regular (a-b) := by
  by_contra hn
  have hgt : 1 < P.val (a-b) := lt_of_not_ge hn
  have hz : P.val (a-b) ≠ 0 := ne_of_gt (zero_lt_one.trans hgt)
  have hlog := WithZero.exp_log hz
  have hl : 0 < WithZero.log (P.val (a-b)) := by
    rw [← hlog] at hgt
    exact WithZero.one_lt_exp_iff.mp hgt
  have hi : WithZero.log (P.val (a-b)) ≤ 1 := by
    rw [← hlog] at hle
    exact WithZero.exp_le_exp.mp hle
  have hh : WithZero.log (P.val (a-b)) = 1 := by omega
  have hpol : P.PoleOfOrder (a-b) 1 := ⟨by decide, by simpa [hh] using hlog.symm⟩
  obtain ⟨s,hs⟩ := he
  rw [hs] at hpol
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) (artinSchreier_pole_order p hp P s hpol)

theorem asTests_impossible_at_unit_difference {p Q : ℕ} (hp : 1 < p) {P : Place k}
    {u v : RatFunc k} (hur : P.Regular u) (hvr : P.Regular v)
    (h₁ : P.PoleOfOrder (asH0 Q u) 1) (h₂ : P.val (asH0 Q v) ≤ WithZero.exp (1 : ℤ))
    (hunit : P.val (u-v) = 1)
    (h₀ : asEquivalent p (asH0 Q u) (asH0 Q v))
    (h₁' : asEquivalent p (asH1 Q u) (asH1 Q v)) : False := by
  have huf : P.val (asH0 Q u) = WithZero.exp (1 : ℤ) := h₁.2
  have hrel (x : RatFunc k) : asH1 Q x = x*asH0 Q x := by simp [asH0,asH1,div_eq_mul_inv]
  have r₀ := asEquivalent_regular_of_le hp h₀ (P.val.map_sub_le huf.le h₂)
  have r₁ : P.Regular (asH1 Q u-asH1 Q v) := by
    apply asEquivalent_regular_of_le hp h₁' (P.val.map_sub_le ?_ ?_)
    · rw [hrel,map_mul,huf]
      exact mul_le_of_le_one_left' hur
    · rw [hrel,map_mul]
      exact (mul_le_of_le_one_left' hvr).trans h₂
  have reg : P.Regular ((u-v)*asH0 Q u) := by
    have h : (u-v)*asH0 Q u = asH1 Q u-asH1 Q v - v*(asH0 Q u-asH0 Q v) := by
      simp only [hrel]
      ring
    rw [h]
    apply P.val.map_sub_le r₁
    rw [map_mul]
    exact mul_le_one' hvr r₀
  have hbad : P.val ((u-v)*asH0 Q u) = WithZero.exp (1 : ℤ) := by rw [map_mul,hunit,one_mul,huf]
  unfold Place.Regular at reg
  rw [hbad] at reg
  simp at reg

theorem card_mul_le_height_of_geometric_zeros (S : Finset L) {y : RatFunc k} (hy : y ≠ 0) {D : ℕ}
    (h : ∀ t ∈ S, (geometricPlace (k := k) t).val y ≤ WithZero.exp (-(D : ℤ))) :
    S.card*D ≤ height y := by
  let f := y.num.map (algebraMap k L)
  have hf : f ≠ 0 := Polynomial.map_ne_zero (RatFunc.num_ne_zero hy)
  have hm (t : L) (ht : t ∈ S) : D ≤ f.rootMultiplicity t := by
    let P : Place k := geometricPlace t
    let v := geometricPrime (k := k) t
    let i := algebraMap (Polynomial k) (RatFunc k)
    have hfrac : y*i y.denom = i y.num := (div_eq_iff (RatFunc.algebraMap_ne_zero y.denom_ne_zero)).mp
      (RatFunc.num_div_denom y) |>.symm
    have hden : P.val (i y.denom) ≤ 1 := (geometricPlace_algebraMap t _).trans_le (v.intValuation_le_one _)
    have hnum : v.intValuation y.num ≤ WithZero.exp (-(D : ℤ)) := by
      calc
        _ = P.val (i y.num) := (geometricPlace_algebraMap t _).symm
        _ = P.val y * P.val (i y.denom) := by rw [← hfrac,map_mul]
        _ ≤ P.val y := mul_le_of_le_one_right' hden
        _ ≤ _ := h t ht
    have hd := (v.intValuation_le_pow_iff_mem _ _).mp hnum
    change y.num ∈ (Ideal.span {minpoly k t})^D at hd
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hd
    have hbase : X-C t ∣ (minpoly k t).map (algebraMap k L) := dvd_iff_isRoot.mpr (by
      simpa [IsRoot.def,eval_map,aeval_def] using minpoly.aeval k t)
    apply (le_rootMultiplicity_iff hf).mpr ((pow_dvd_pow_of_dvd hbase D).trans ?_)
    simpa [f] using Polynomial.map_dvd (algebraMap k L) hd
  calc
    S.card*D = ∑ t ∈ S, D := by simp
    _ ≤ ∑ t ∈ S, f.rootMultiplicity t := Finset.sum_le_sum hm
    _ ≤ f.natDegree := ProjectiveLine.sum_rootMultiplicity_le _ _
    _ ≤ height y := by simp [f,height]

end
end Fpt
