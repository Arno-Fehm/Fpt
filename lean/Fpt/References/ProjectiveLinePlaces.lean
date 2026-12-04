import Fpt.References.ProjectiveLine
import Fpt.Section01.Notation
import Fpt.References.Daans
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-! Regular closed places detected by simple geometric roots. A root over the
algebraic closure determines the closed point cut out by its minimal
polynomial over the constant field. -/
namespace Fpt
open Polynomial
open scoped Classical
noncomputable section

variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

theorem polynomial_pth_root_of_derivative_zero [Finite k] {f : Polynomial k}
    (h : f.derivative = 0) : ∃ g : Polynomial k, g^p = f := by
  rw [← Polynomial.expand_contract p h hp.out.ne_zero, polynomial_expand_eq]
  exact ⟨_,rfl⟩

theorem wronskian_ne_zero_of_no_pth_root [Finite k] {u : RatFunc k}
    (hu : ∀ x : RatFunc k, x^p ≠ u) : ProjectiveLine.wronskian u.num u.denom ≠ 0 := by
  intro h
  have hw : Polynomial.wronskian u.num u.denom = 0 := by
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  obtain ⟨h₁, h₂⟩ := u.isCoprime_num_denom.wronskian_eq_zero_iff.mp hw
  obtain ⟨a,ha⟩ := polynomial_pth_root_of_derivative_zero (p := p) h₁
  obtain ⟨b,hb⟩ := polynomial_pth_root_of_derivative_zero (p := p) h₂
  apply hu (algebraMap (Polynomial k) (RatFunc k) a / algebraMap _ _ b)
  rw [div_pow, ← map_pow, ← map_pow, ha, hb, RatFunc.num_div_denom]

theorem projectiveLine_finiteFieldTargets {K : Type*} [Field K] [IsAlgClosed K] [CharP K p]
    (s : ℕ) (hs : 0 < s) :
    (((X : Polynomial K)^(p^s)-X).roots.toFinset).card = p^s := by
  have hsep : ((X : Polynomial K)^(p^s)-X).Separable := by
    rw [separable_def]
    simp [derivative_pow, zero_pow hs.ne']
    exact ⟨0,-1,by simp⟩
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hs.ne' hp.out.one_lt]

theorem projectiveLineWronskian_map {K : Type*} [Field K] (i : k →+* K) (a b : Polynomial k) :
    ProjectiveLine.wronskian (a.map i) (b.map i) = (ProjectiveLine.wronskian a b).map i := by
  simp [ProjectiveLine.wronskian, derivative_map]

/-- A numerator for u^Q−u, with exact denominator B^(Q+1). -/
def gNumerator (A B : Polynomial k) (Q : ℕ) := A^Q*B - A*B^Q

theorem g_eq_from_fraction (A B : Polynomial k) (Q : ℕ) (hB : B ≠ 0) :
    g Q (algebraMap (Polynomial k) (RatFunc k) A / algebraMap _ _ B) =
    algebraMap _ _ (gNumerator A B Q) / (algebraMap (Polynomial k) (RatFunc k) B)^(Q+1) := by
  have hn : algebraMap (Polynomial k) (RatFunc k) B ≠ 0 := RatFunc.algebraMap_ne_zero hB
  simp only [g, gNumerator, map_sub, map_mul, map_pow, div_pow, pow_succ]
  field_simp

theorem exists_simple_geometric_g_zero [Finite k] {u : RatFunc k} (hu : ∀ x : RatFunc k, x^p ≠ u)
    (s : ℕ) (hQ : 5 ≤ p^s) : ∃ t : AlgebraicClosure k,
      aeval t (gNumerator u.num u.denom (p^s)) = 0 ∧
      aeval t (gNumerator u.num u.denom (p^s)).derivative ≠ 0 ∧ aeval t u.denom ≠ 0 := by
  let K := AlgebraicClosure k
  let i := algebraMap k K
  let A := u.num.map i
  let B := u.denom.map i
  let Q := p^s
  let Y := ((X : Polynomial K)^Q-X).roots.toFinset
  have hs : 0 < s := by
    cases s with
    | zero => simp at hQ
    | succ n => exact Nat.succ_pos n
  have hcard : 5 ≤ Y.card := by simpa [Y,Q,projectiveLine_finiteFieldTargets s hs] using hQ
  have hc : IsCoprime A B := u.isCoprime_num_denom.map (Polynomial.mapRingHom i)
  have hW : ProjectiveLine.wronskian A B ≠ 0 := by
    rw [show ProjectiveLine.wronskian A B = _ from projectiveLineWronskian_map i _ _]
    exact Polynomial.map_ne_zero (wronskian_ne_zero_of_no_pth_root hu)
  obtain ⟨y,hy,t,ht⟩ := ProjectiveLine.exists_affine_simple hc hW Y hcard
  have hyQ : y^Q = y := by
    have he := (mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K (by omega : 1<Q))).mp
      (Multiset.mem_toFinset.mp hy)
    simpa [IsRoot.def,sub_eq_zero] using he
  let H := A-C y*B
  have hnH : H ≠ 0 := ProjectiveLine.fiber_nonzero hW (some y)
  have hr : H.IsRoot t := (rootMultiplicity_pos hnH).mp (by change 0 < (A-C y*B).rootMultiplicity t; omega)
  have hder : ¬ H.derivative.IsRoot t := by
    intro h
    have hlt := (one_lt_rootMultiplicity_iff_isRoot hnH).mpr ⟨hr,h⟩
    change 1 < (A-C y*B).rootMultiplicity t at hlt
    omega
  have hAt : A.eval t = y*B.eval t := by simpa [H, IsRoot.def, sub_eq_zero] using hr
  have hBt : B.eval t ≠ 0 := by
    intro hz
    obtain ⟨a,b,h⟩ := hc
    have he := congrArg (Polynomial.eval t) h
    simp [hAt,hz] at he
  have hd : A.derivative.eval t - y*B.derivative.eval t ≠ 0 := by
    simpa [H, IsRoot.def, derivative_mul] using hder
  have hcast : (Q : Polynomial k) = 0 := by
    rw [show Q = p^s from rfl, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hs.ne']
  have hd₁ : (u.num ^ Q).derivative = 0 := by simp [derivative_pow,hcast]
  have hd₂ : (u.denom ^ Q).derivative = 0 := by simp [derivative_pow,hcast]
  have h_eval (f : Polynomial k) : aeval t f = (f.map i).eval t := by
    rw [aeval_def, eval_map]
  refine ⟨t, ?_, ?_, ?_⟩
  · change aeval t (gNumerator u.num u.denom Q) = 0
    rw [gNumerator,map_sub,map_mul,map_mul,map_pow,map_pow]
    simp only [h_eval]
    change A.eval t ^ Q * B.eval t - A.eval t * B.eval t^Q = 0
    rw [hAt, mul_pow, hyQ]
    ring
  · change aeval t (gNumerator u.num u.denom Q).derivative ≠ 0
    simp only [gNumerator, derivative_mul, hd₁, hd₂, zero_mul, mul_zero, zero_add,
      add_zero, map_mul, map_sub, map_pow]
    simp only [h_eval, ← derivative_map]
    change A.eval t ^ Q * B.derivative.eval t - A.derivative.eval t * B.eval t ^ Q ≠ 0
    rw [hAt, mul_pow, hyQ]
    intro he
    apply (mul_ne_zero (pow_ne_zero Q hBt) hd)
    linear_combination -he
  · simpa only [h_eval] using hBt

/-- The simple-root criterion produces a place over the original constant
field, even if the geometric zero is not rational over that field. -/
theorem regular_place_of_simple_zero {A B D : Polynomial k} {K : Type*} [Field K] [Algebra k K]
    {t : K} (ht : IsIntegral k t) (hD : aeval t D = 0) (hD' : aeval t D.derivative ≠ 0)
    (hB : aeval t B ≠ 0) :
    ∃ P : Place k, P.Regular (algebraMap (Polynomial k) (RatFunc k) A / algebraMap _ _ B) ∧
      P.val (algebraMap (Polynomial k) (RatFunc k) D) = WithZero.exp (-1 : ℤ) ∧
      P.val (algebraMap (Polynomial k) (RatFunc k) B) = 1 := by
  let M := minpoly k t
  have hm := minpoly.irreducible ht
  let v : IsDedekindDomain.HeightOneSpectrum (Polynomial k) := ⟨Ideal.span {M},
    (Ideal.span_singleton_prime hm.ne_zero).mpr hm.prime, mt Ideal.span_singleton_eq_bot.mp hm.ne_zero⟩
  obtain ⟨E,hE⟩ := minpoly.dvd k t hD
  have hE' : ¬ M ∣ E := by
    rintro ⟨f,hf⟩
    apply hD'
    rw [hE,hf]
    simp [derivative_mul,M,minpoly.aeval]
  have hE1 : v.intValuation E = 1 := v.intValuation_eq_one_iff.mpr (by
    change E ∉ Ideal.span {M}; simpa [Ideal.mem_span_singleton] using hE')
  have hB1 : v.intValuation B = 1 := v.intValuation_eq_one_iff.mpr (by
    change B ∉ Ideal.span {M}; simpa [M, Ideal.mem_span_singleton, minpoly.dvd_iff] using hB)
  have hv (f : Polynomial k) : Place.val (some v) (algebraMap (Polynomial k) (RatFunc k) f) =
      v.intValuation f := v.valuation_of_algebraMap f
  refine ⟨some v, ?_, ?_, (hv B).trans hB1⟩
  · rw [Place.Regular,map_div₀,hv,hv,hB1,div_one]
    exact v.intValuation_le_one _
  · rw [hv,hE,map_mul,hE1,mul_one]
    exact v.intValuation_singleton hm.ne_zero rfl

theorem exists_regular_pole_asH0 {Q : ℕ} [Finite k] (hQpow : IsPower p Q) (hQ : 5 ≤ Q)
    {u u₀ : RatFunc k} {d : ℕ} (hroot : u₀^(p^d) = u) (hsep : ¬HasRootAtDepth p u₀ 1) :
    ∃ P : Place k, P.Regular u ∧ P.PoleOfOrder (asH0 Q u) (p^d) := by
  obtain ⟨s,rfl⟩ := hQpow
  have hu : ∀ x : RatFunc k, x^p ≠ u₀ := fun x he => hsep ⟨x,by simpa using he⟩
  obtain ⟨t,hD,hD',hB⟩ := exists_simple_geometric_g_zero hu s hQ
  obtain ⟨P,hr,hval,hden⟩ := regular_place_of_simple_zero (A := u₀.num)
    ((Algebra.IsAlgebraic.isAlgebraic t).isIntegral) hD hD' hB
  rw [RatFunc.num_div_denom] at hr
  have hfrac := g_eq_from_fraction u₀.num u₀.denom (p^s) u₀.denom_ne_zero
  rw [RatFunc.num_div_denom] at hfrac
  have hg : P.val (g (p^s) u₀) = WithZero.exp (-1 : ℤ) := by
    rw [hfrac, map_div₀, map_pow, hval, hden, one_pow, div_one]
  refine ⟨P, ?_, pow_pos hp.out.pos _, ?_⟩
  · rw [← hroot, Place.Regular, map_pow]
    exact pow_le_one₀ zero_le hr
  · rw [← hroot, asH0_frob (p := p), asH0, one_div, map_pow, map_inv₀, hg]
    simp

end
end Fpt
