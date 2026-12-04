import Fpt.Section02.PowerModel
import Fpt.References.DaansOrbit
import Fpt.References.ShiftedFiber
import Fpt.Section01.DepthLaws

/-! The two geometric tests in the proof of the ordinary-power relation.
The first determines the candidate up to a constant. The second fixes that
constant, including the possible zero scalar. -/
namespace Fpt.Power
open Polynomial Arithmetic
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}
variable {k : Type} [Field k] [Finite k] [CharP k p]

def base (Q : ℕ) {R : Type*} [Ring R] (shift : Bool) (x : R) : R :=
  g Q x + if shift then 1 else 0

omit [Finite k] in
theorem base_as_constant (shift : Bool) (u : RatFunc k) :
    base Q shift u=g Q u+RatFunc.C (if shift then 1 else 0 : k) := by cases shift <;> simp [base]
omit [Finite k] in
theorem height_base (hu : 1<Q) (shift : Bool) (u : RatFunc k) :
    height (base Q shift u)=Q*height u := by rw [base_as_constant,height_add_constant,height_g u hu]

omit [Finite k] in
theorem base_frob (shift : Bool) (u : RatFunc k) (d : ℕ) :
    base Q shift (u^(p^d))=(base Q shift u)^(p^d) := by
  cases shift <;> simp [base,add_pow_char_pow,g_frob (p := p)]

omit [Finite k] in
theorem base_separating (hQp : IsPower p Q) (hQ : 1<Q) (shift : Bool)
    {u : RatFunc k} (hu : ¬HasRootAtDepth p u 1) :
    ¬HasRootAtDepth p (base Q shift u) 1 := by
  obtain ⟨s,rfl⟩ := hQp
  cases s with
  | zero => simp at hQ
  | succ s =>
    intro hb
    have hpow : HasRootAtDepth p (u^(p^(s+1))) 1 :=
      ⟨u^(p^s),by rw [pow_one,← pow_mul,pow_succ]⟩
    have hc : HasRootAtDepth p (if shift then (1:RatFunc k) else 0) 1 := by
      cases shift
      · exact ⟨0,by simp [hp.out.ne_zero]⟩
      · exact ⟨1,by simp⟩
    have h := (hpow.add hc).sub hb
    dsimp only [base,g] at h
    rw [show u^p^(s+1)+(if shift then 1 else 0)-(u^p^(s+1)-u+(if shift then 1 else 0))=u by ring] at h
    exact hu h

theorem regular_parameter_of_base {P : Place k} {u : RatFunc k} (hQ : 1<Q) (shift : Bool)
    (hb : P.Regular (base Q shift u)) : P.Regular u := by
  have hc := P.regular_constant (show IsConstant (RatFunc.C (if shift then 1 else 0 : k)) from ⟨_,rfl⟩)
  have hg := P.val.map_sub_le hb hc
  rw [base_as_constant,add_sub_cancel_right] at hg
  by_contra h
  have hu : 1<P.val u := lt_of_not_ge h
  have hv : P.val u < P.val (u^Q) := by
    rw [map_pow]
    simpa using pow_lt_pow_right₀ hu hQ
  rw [g,P.val.map_sub_eq_of_lt_left hv] at hg
  exact (hu.trans hv).not_ge hg

theorem regular_aeval (P : Place k) {z : RatFunc k} (hz : P.Regular z) (f : Polynomial k) :
    P.Regular (aeval z f) := by
  induction f using Polynomial.recOnHorner with
  | M0 => simp [Place.Regular]
  | MC f a _ _ ih =>
    simp only [map_add,aeval_C]
    exact P.val.map_add_le ih (P.regular_constant ⟨a,rfl⟩)
  | MX f _ ih =>
    simp only [map_mul,aeval_X,Place.Regular]
    exact mul_le_one' ih hz

theorem congruence_at_base (P : Place k) {b : RatFunc k} (hb : P.Regular b) {B n : ℕ}
    (hd : P.val (g B b)<1) : P.val (b^n-b^(H B n))<1 := by
  let Xk := (X : Polynomial k)
  obtain ⟨q,hq⟩ := frobenius_difference_dvd Xk B n
  have he : b^n-b^(H B n) = (g B b) * aeval b q := by
    simpa [Xk,g] using congrArg (aeval b) hq
  rw [he,map_mul]
  exact (mul_le_of_le_one_right' (regular_aeval P hb q)).trans_lt hd

omit [Finite k] in
theorem congruence_at_one (P : Place k) {b : RatFunc k} (hb : P.Regular b) {n : ℕ}
    (hd : P.val (b-1)<1) : P.val (b^n-1)<1 := by
  rw [← geometric_witness b n,map_mul]
  apply (mul_le_of_le_one_right' ?_).trans_lt hd
  apply P.val.map_sum_le
  intro i _
  simpa [map_pow] using pow_le_one₀ zero_le hb (n := i)

theorem parameter_scaled_zero {b : RatFunc k} (hsep : ¬HasRootAtDepth p b 1) {m : ℕ} (hm : 0<m)
    {y : RatFunc k} (hy : y≠0) (hlarge : height y < (p^m-5)*height b) :
    ∃ P : Place k, P.Regular b ∧ P.val (g (p^m) b)=WithZero.exp (-1:ℤ) ∧ 1≤P.val y := by
  have hfree : ∀ x : RatFunc k, x^p≠b := fun x he => hsep ⟨x,by simpa using he⟩
  have hw : (ProjectiveLine.wronskian b.num b.denom).natDegree < 2*height b :=
    ProjectiveLine.affineWronskian_degree (wronskian_ne_zero_of_no_pth_root hfree)
  have h₅ : 5≤p^m := by by_contra! ht; rw [Nat.sub_eq_zero_of_le ht.le,zero_mul] at hlarge; omega
  have hspl : p^m-1=(p^m-5)+4 := by omega
  have hdeg : y.num.natDegree+2*(ProjectiveLine.wronskian b.num b.denom).natDegree <
      (p^m-1)*height b := by
    have hnum : y.num.natDegree≤height y := Nat.le_max_left _ _
    rw [hspl,Nat.add_mul]
    omega
  obtain ⟨t,hD,hD',hB,hnum⟩ :=
    simple_geometric_g_zero_outside hfree m hm (RatFunc.num_ne_zero hy) hdeg
  let P : Place k := geometricPlace t
  refine ⟨P,geometricPlace_regular t hB,?_,?_⟩
  · have he := g_eq_from_fraction b.num b.denom (p^m) b.denom_ne_zero
    rw [RatFunc.num_div_denom] at he
    rw [he,map_div₀,map_pow,geometricPlace_unit t hB,one_pow,div_one,geometricPlace_simple t hD hD']
  · have he := y.num_div_denom
    have hden : P.val (algebraMap _ (RatFunc k) y.denom)≤1 :=
      (geometricPlace_algebraMap t _).trans_le ((geometricPrime t).intValuation_le_one _)
    have hn : 0<P.val (algebraMap _ (RatFunc k) y.denom) :=
      pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero y.denom_ne_zero))
    rw [← he,map_div₀,geometricPlace_unit t hnum]
    exact (le_div_iff₀ hn).mpr (by simpa using hden)

theorem translated_base_test (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (shift : Bool) {u b' x₁ ζ : RatFunc k} {d C n m : ℕ} (hu₀ : ¬HasRootAtDepth p u 1)
    (hbound : HeightBound p ℓ Q Φ C b' (u^(p^d))) (hz : IsConstant ζ)
    (hsize : C+n*Q<(p^m-5)*Q)
    (he : (g (p^m) (base Q shift (u^(p^d))))*x₁ =
      (b'-ζ*(base Q shift (u^(p^d)))^(H (p^m) n))^ℓ)
    (hpass : Φ.Holds x₁ (u^(p^d))) : b'=ζ*(base Q shift (u^(p^d)))^n := by
  let b₀ := base Q shift u
  let b := base Q shift (u^(p^d))
  let D := p^d
  let B := p^m
  have hD : 0<D := pow_pos hp.out.pos d
  have hcop : ¬ℓ∣D := fun h => (hΦ.prime.coprime_iff_not_dvd.mp hΦ.coprime) (hΦ.prime.dvd_of_dvd_pow h)
  have hb : b=b₀^D := base_frob shift u d
  have hdepu : HasRootAtDepth p (u^(p^d)) d := ⟨u,rfl⟩
  have ⟨hroot,hh⟩ := heightBound_sound hΦ hQp hQ hbound hdepu
  have hzroot : HasRootAtDepth p ζ d := (natCast_le_depth_iff ..).mp
    (by rw [(depth_eq_top_iff (p := p) ζ).mpr hz]; exact le_top)
  have hyroot : HasRootAtDepth p (b'-ζ*b^n) d :=
    hroot.sub (hzroot.mul ⟨b₀^n,by rw [hb,← pow_mul,← pow_mul,Nat.mul_comm]⟩)
  obtain ⟨y,hy⟩ := hyroot
  have hby : height y ≤ (C+n*Q)*height u := by
    have h₀ := height_sub_le b' (ζ*b^n)
    have h₁ := height_mul_le ζ (b^n)
    have hbn : height (b^n)=n*(D*(Q*height u)) := by
      rw [height_pow,hb,height_pow,height_base (by omega)]
    rw [(height_eq_zero_iff _).mpr hz,zero_add,hbn] at h₁
    rw [height_pow] at hh
    rw [← hy,height_pow] at h₀
    have hle : D*height y ≤ D*((C+n*Q)*height u) := by
      calc
        D*height y ≤ height b' + height (ζ*b^n) := h₀
        _ ≤ C*(D*height u)+n*(D*(Q*height u)) := Nat.add_le_add hh h₁
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hle hD
  have hesum : height u > 0 := Nat.pos_of_ne_zero (fun z => separating_nonconstant hu₀ ((height_eq_zero_iff _).mp z))
  have hlarge : height y < (B-5)*height b₀ := by
    rw [show height b₀=Q*height u from height_base (by omega) shift u,← Nat.mul_assoc]
    exact hby.trans_lt (Nat.mul_lt_mul_of_pos_right hsize hesum)
  have hm : 0<m := by
    by_contra! h
    have h₀ : m=0 := by omega
    simp [h₀] at hsize
  by_contra hne
  have hy₀ : y ≠ 0 := by intro h; rw [h,zero_pow hD.ne'] at hy; exact hne (sub_eq_zero.mp hy.symm)
  obtain ⟨P,hbreg,hgb,hyv⟩ := parameter_scaled_zero (base_separating hQp (by omega) shift hu₀) hm hy₀ hlarge
  have hureg := regular_parameter_of_base (by omega) shift hbreg
  have hur : P.Regular (u^(p^d)) := by
    unfold Place.Regular
    rw [map_pow]
    exact pow_le_one₀ zero_le hureg
  have hbr : P.Regular b := by
    unfold Place.Regular
    rw [hb,map_pow]
    exact pow_le_one₀ zero_le hbreg
  have hden : P.val (g B b)=WithZero.exp (-(D:ℤ)) := by
    rw [hb,g_frob (p := p),map_pow,hgb,← WithZero.exp_nsmul]
    congr 1
    simp [D]
  have hres := residue_agreement hΦ P hur hpass hD hcop hden he
  have hcong := congruence_at_base P (n := n) hbr
    (hden.trans_lt (WithZero.exp_lt_one_iff.mpr (by exact_mod_cast neg_neg_of_pos (by exact_mod_cast hD : (0:ℤ)<D))))
  have hzz : P.val (ζ*(b^(H B n)-b^n))<1 := by
    rw [map_mul,P.val.map_sub_swap]
    exact (mul_le_of_le_one_left' (P.regular_constant hz)).trans_lt hcong
  have hdr : P.val (b'-ζ*b^n)<1 := by
    rw [show b'-ζ*b^n=(b'-ζ*b^(H B n))+ζ*(b^(H B n)-b^n) by ring]
    exact P.val.map_add_lt hres hzz
  rw [← hy,map_pow] at hdr
  exact hdr.not_ge (one_le_pow₀ hyv)

theorem scalar_last_test (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (shift : Bool) {u ζ x₂ : RatFunc k} {n d : ℕ} (hu : ¬HasRootAtDepth p u 1)
    (hz : IsConstant ζ) (he : (base Q shift (u^(p^d))-1)*x₂=ζ*(base Q shift (u^(p^d)))^n-1)
    (ht : Φ.Holds x₂ (u^(p^d))) : ζ=1 := by
  let b₀ := base Q shift u
  let b := base Q shift (u^(p^d))
  let D := p^d
  have hD : 0<D := pow_pos hp.out.pos d
  have hb : b=b₀^D := base_frob shift u d
  obtain ⟨P,hreg,hν⟩ := exists_regular_shifted_zero hu hQp (by omega)
    (if shift then 0 else 1 : k)
  have hm : b₀-1=g Q u-RatFunc.C (if shift then 0 else 1 : k) := by
    cases shift <;> simp [b₀,base]
  have hden : P.val (b-1)=WithZero.exp (-(D:ℤ)) := by
    have hrewrite : b-1=(b₀-1)^D := by simp [hb,D,sub_pow_char_pow]
    rw [hrewrite,map_pow,hm,hν,← WithZero.exp_nsmul]
    congr 1
    simp
  have hlow : P.val (b-1)<1 := hden.trans_lt (WithZero.exp_lt_one_iff.mpr (by exact_mod_cast neg_neg_of_pos (by exact_mod_cast hD : (0:ℤ)<D)))
  have hbr : P.Regular b := by
    rw [show b=(b-1)+1 by ring]
    apply P.val.map_add_le hlow.le
    exact (map_one _).le
  by_contra hne
  have hunit : P.val (ζ-1)=1 := P.val_constant_unit (constant_sub hz ⟨1,by simp⟩) (sub_ne_zero.mpr hne)
  have hsmall : P.val (ζ*(b^n-1))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (P.regular_constant hz)).trans_lt (congruence_at_one P hbr hlow)
  have hnum : P.val (ζ*b^n-1)=1 := by
    rw [show ζ*b^n-1=ζ*(b^n-1)+(ζ-1) by ring,
      P.val.map_add_eq_of_lt_right (hsmall.trans_eq hunit.symm),hunit]
  have hden₀ : b-1≠0 := fun he => WithZero.exp_ne_zero (hden.symm.trans (he ▸ map_zero _))
  have hx := (eq_div_iff hden₀).mpr (show x₂*(b-1)=ζ*b^n-1 by rw [mul_comm]; exact he)
  have horder : P.PoleOfOrder x₂ D := by
    refine ⟨hD,?_⟩
    rw [hx,map_div₀,hnum,hden,one_div,← WithZero.exp_neg,neg_neg]
  have hreg' : P.Regular (u^(p^d)) := by
    unfold Place.Regular
    rw [map_pow]
    exact pow_le_one₀ zero_le hreg
  exact (hΦ.prime.coprime_iff_not_dvd.mp hΦ.coprime)
    (hΦ.prime.dvd_of_dvd_pow (hΦ.sound k _ _ ht P hreg' _ horder))

/-- Proposition 2.22(a), for the two bases used by the packing formula. -/
theorem powerTest_sound (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u b' z : RatFunc k} (shift : Bool) (hu : ¬IsConstant u)
    {n d : ℕ} {P : Place k} (mark : Marked p Q u d P) (hz : P.val z=P.val (g Q u)^n)
    (h : (powerTest p ℓ Q Φ F).Realize ![base Q shift u,b',z,u]) : b'=(base Q shift u)^n := by
  let b := base Q shift u
  obtain ⟨c,i,j,a,a',b₁,b₂,x₁,x₂,he,hR,hbound,hai,hbj,hbi,h₁,hΦ₁,h₂,hΦ₂⟩ := (power_iff ..).mp h
  obtain ⟨v,hv,hs⟩ := interpreted_sound hΦ hQp hQ hF (sizeRelation p Q) ![z,c,i,j,u] hu mark hR
  have hn : v 0=n := mark.injective ((hv 0).symm.trans hz)
  have ⟨hprod,hsize⟩ := (size_iff v).mp hs
  rw [hn] at hprod hsize
  let C := v 1
  let m := v 2
  let B := p^m
  have hi : P.val i=P.val (g Q u)^m := hv 2
  have hj : P.val j=P.val (g Q u)^(m*n) := (show P.val j=P.val (g Q u)^(v 3) from hv 3).trans (by rw [hprod])
  have ha : a'=a^B := syncTest_sound hΦ hQp hQ hF hu mark hi hai
  have hb₁ : b₁=b^(B^n) := by
    rw [show B^n=p^(m*n) from (pow_mul ..).symm]
    exact syncTest_sound hΦ hQp hQ hF hu mark hj hbj
  have hb₂ : b₂=b^B := syncTest_sound hΦ hQp hQ hF hu mark hi hbi
  have hB : 1<B := by
    by_contra! hbad
    change C+n*Q<(B-5)*Q at hsize
    rw [Nat.sub_eq_zero_of_le (by omega : B≤5),zero_mul] at hsize
    omega
  have hnc : ¬IsConstant b := by
    intro h
    have hh := (height_eq_zero_iff _).mpr h
    rw [show height b=Q*height u from height_base (by omega) shift u] at hh
    exact hu ((height_eq_zero_iff _).mp ((Nat.mul_eq_zero.mp hh).resolve_left (by omega)))
  have hb₀ : b≠0 := fun h => hnc ⟨0,by simpa only [map_zero] using h⟩
  rw [ha,hb₁] at he
  obtain ⟨ζ,hfix,hscalar⟩ := scalar_of_balance hb₀ he
  have hconstant : IsConstant ζ := by
    by_contra hz'
    exact (g_ne_zero_of_nonconstant hz' hB) (sub_eq_zero.mpr hfix)
  obtain ⟨_,hH⟩ := heightTest_sound hΦ hQp hQ hF hu mark (show P.val c=P.val (g Q u)^C from hv 1) hbound
  obtain ⟨u₀,huu,hsep⟩ := mark.separating
  rw [hb₂,hscalar] at h₁
  have halg : b'=ζ*b^n := by
    have h' := translated_base_test hΦ hQp hQ shift (d := d) (m := m) (x₁ := x₁) (n := n) hsep
      (by simpa only [huu] using hH) hconstant hsize
      (by simpa only [huu,b,B,g] using h₁) (by simpa only [huu] using hΦ₁)
    simpa only [huu,b] using h'
  rw [halg] at h₂
  have hh : ζ=1 := scalar_last_test hΦ hQp hQ shift (d := d) (n := n) (x₂ := x₂) hsep hconstant
    (by simpa only [huu,b] using h₂) (by simpa only [huu] using hΦ₂)
  simpa only [hh,one_mul,b] using halg

end
end Fpt.Power
