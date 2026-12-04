import Fpt.Section03.CharThree.Formula
import Fpt.Section02.PoleComparison

/-! The negative implication of the characteristic-three pole predicate.
Valuations use the multiplicative convention: a pole of order m has value
exp(m). The parity calculation applies also at infinity and for constant u. -/

namespace Fpt.CharThree
noncomputable section

private theorem pow_value {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K} {i : ℤ}
    (hx : v x=WithZero.exp i) (n : ℕ) :
    v (x^n)=WithZero.exp ((n : ℤ)*i) := by
  rw [map_pow,hx,← WithZero.exp_nsmul,nsmul_eq_mul]

private theorem mul_value {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K} {i j : ℤ}
    (hx : v x=WithZero.exp i) (hy : v y=WithZero.exp j) :
    v (x*y)=WithZero.exp (i+j) := by rw [map_mul,hx,hy,WithZero.exp_add]

/-- The correction G³w⁴ cannot cancel the pole of G when its order is odd.
The surviving pole still has odd order. -/
theorem lambda_odd {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    {g : K} {h : ℤ} (hg : v g=WithZero.exp h) (hpos : 0<h) (hodd : ¬ 2 ∣ h) (w : K) :
    ∃ i : ℤ, 0 < i ∧ (¬ 2 ∣ i) ∧ v (lambda g w) = WithZero.exp i := by
  by_cases hw : w=0
  · exact ⟨h,hpos,hodd,by simpa [hw,lambda] using hg⟩
  let j := WithZero.log (v w)
  have hwv : v w=WithZero.exp j := (WithZero.exp_log ((map_ne_zero v).mpr hw)).symm
  have ht : v (g^3*w^4) = WithZero.exp (3*h+4*j) :=
    mul_value v (pow_value v hg 3) (pow_value v hwv 4)
  by_cases hlt : 3*h+4*j < h
  · exact ⟨h,hpos,hodd,(v.map_add_eq_of_lt_left (by rw [ht,hg,WithZero.exp_lt_exp]; exact hlt)).trans hg⟩
  · have hgt : h < 3*h+4*j := by omega
    exact ⟨3*h+4*j,by omega,by omega,
      (v.map_add_eq_of_lt_right (by rw [hg,ht,WithZero.exp_lt_exp]; exact hgt)).trans ht⟩

/-- Every value of the quartic has even valuation when its parameter has an
odd-order pole. In particular the quartic has no zero over this valued field. -/
theorem quartic_even {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    {l : K} {h : ℤ} (hl : v l=WithZero.exp h) (hh : 0<h) (ho : ¬2 ∣ h) (x : K) :
    ∃ r : ℤ, v (quartic l x) = WithZero.exp (2*r) := by
  have hl2 : v (l^2) = WithZero.exp (2*h) := pow_value v hl 2
  have hA : v (A l) = WithZero.exp (2*h) :=
    (v.map_add_eq_of_lt_right (by rw [map_one,hl2,WithZero.one_lt_exp_iff]; omega)).trans hl2
  by_cases hx : x=0
  · exact ⟨0,by simp [quartic,hx]⟩
  let j := WithZero.log (v x)
  have hxv : v x=WithZero.exp j := (WithZero.exp_log ((map_ne_zero v).mpr hx)).symm
  have ht : v (A l*x^4)=WithZero.exp (2*h+4*j) := mul_value v hA (pow_value v hxv 4)
  have main (hd : v (x+1) < v (A l*x^4)) :
      v (quartic l x) = WithZero.exp (2*(h+2*j)) := by
    rw [quartic,add_assoc,v.map_add_eq_of_lt_left hd,ht]
    congr 1
    ring
  by_cases hj : 0≤j
  · refine ⟨h+2*j,main ?_⟩
    rw [ht]
    have hs : v (x+1) ≤ WithZero.exp j := v.map_add_le hxv.le (by rw [map_one,WithZero.one_le_exp_iff]; exact hj)
    exact hs.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
  · have hs : v (x+1)=1 := (v.map_add_eq_of_lt_right (by rw [hxv,map_one,WithZero.exp_lt_one_iff]; omega)).trans v.map_one
    by_cases hn : 0<2*h+4*j
    · exact ⟨h+2*j,main (by rw [hs,ht,WithZero.one_lt_exp_iff]; exact hn)⟩
    · have hn' : 2*h+4*j<0 := by omega
      refine ⟨0,?_⟩
      rw [quartic,add_assoc,v.map_add_eq_of_lt_right (by rw [ht,hs,WithZero.exp_lt_one_iff]; exact hn'),hs]
      simp

variable {k : Type} [Field k] [Finite k] [CharP k 3]

/-- Regularity passes through the symmetric Frobenius test in either direction,
and also on a pair of constant elements. -/
theorem frob_regular {u s : RatFunc k} (hs : frob.Holds u s) {P : Place k} (hu : P.Regular u) :
    P.Regular s := by
  have ht := (symFrobFormula_realize (p := 3) (Q := 27) u s).mp hs
  have hp : IsPower 3 27 := ⟨3,rfl⟩
  by_cases hc : IsConstant u
  · exact P.regular_constant ((symFrobTests_mixed hp (by decide) ht).mp hc)
  obtain ⟨l,m,he⟩ := symTests_commonFrob hp (by decide) hc ht
  have hv : P.val (s^(3^m)) ≤ 1 := by
    rw [← he,map_pow]
    exact pow_le_one₀ zero_le hu
  by_contra h
  have hgt : 1 < P.val s := lt_of_not_ge h
  rw [map_pow] at hv
  exact (one_lt_pow₀ hgt (by positivity : (3:ℕ)^m ≠ 0)).not_ge hv

/-- Soundness in the precise form used by IsPolePredicate. -/
theorem sound (k : Type) [Field k] [Finite k] [CharP k 3] (b u : RatFunc k)
    (h : formula.Holds b u) (P : Place k) (hu : P.Regular u) (m : ℕ) (hb : P.PoleOfOrder b m) :
    2 ∣ m := by
  by_contra hodd
  obtain ⟨s,w₁,w₂,x,y,z,hs,hn,he⟩ := (formula_iff ..).mp h
  have hrs := frob_regular hs hu
  have hc : P.PoleOfOrder (c b s) m := by
    rw [c,add_comm]
    exact hb.add_regular (by rw [Place.Regular,map_pow]; exact pow_le_one₀ zero_le hrs)
  have hg : P.PoleOfOrder (G (c b s)) (m*9) :=
    (hc.pow (q:=9) (by decide)).sub_lower hc (by have := hc.1; omega)
  have hp : (0:ℤ)<(m*9 : ℕ) := by exact_mod_cast hg.1
  have hodd' : ¬(2 : ℤ) ∣ ((m*9 : ℕ) : ℤ) := by omega
  obtain ⟨i₁,hi₁,ho₁,hl₁⟩ := lambda_odd P.val hg.2 hp hodd' w₁
  obtain ⟨i₂,hi₂,ho₂,hl₂⟩ := lambda_odd P.val hg.2 hp hodd' w₂
  obtain ⟨r₁,hr₁⟩ := quartic_even P.val hl₁ hi₁ ho₁ x
  obtain ⟨r₂,hr₂⟩ := quartic_even P.val hl₂ hi₂ ho₂ y
  have hz : z ≠ 0 := by intro hz; simp [hz] at hn
  let j := WithZero.log (P.val z)
  have hvz : P.val z=WithZero.exp j := (WithZero.exp_log ((map_ne_zero P.val).mpr hz)).symm
  have hev := congrArg P.val he
  rw [mul_value P.val hc.2 (pow_value P.val hvz 2),mul_value P.val hr₁ hr₂,WithZero.exp_inj] at hev
  omega

end
end Fpt.CharThree
