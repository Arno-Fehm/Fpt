import Fpt.Section02.FiberBounds
import Fpt.Section02.PolynomialTests

/-! The orientation and synchronization of symmetric Frobenius orbits. -/
namespace Fpt
open Polynomial
noncomputable section

variable {k : Type} [Field k] [Finite k] {p Q ℓ : ℕ} [hp : Fact p.Prime] [CharP k p]

def SymFrobTests (p Q : ℕ) {K : Type*} [Field K] (a b : K) : Prop :=
  asEquivalent p (asH0 Q a) (asH0 Q b) ∧ asEquivalent p (asH1 Q a) (asH1 Q b)

theorem symFrobTests_mixed (hQpow : IsPower p Q) (hQ : 5 ≤ Q) {a b : RatFunc k}
    (h : SymFrobTests p Q a b) : IsConstant a ↔ IsConstant b := by
  have hconst {x : RatFunc k} (hc : IsConstant x) : IsConstant (asH0 Q x) := by
    obtain ⟨z,rfl⟩ := hc
    exact ⟨asH0 Q z,by simp [asH0,g]⟩
  constructor
  · intro ha
    by_contra hb
    exact asH0_not_constant_class hb (hconst ha) hQpow hQ (asEquivalent_symm h.1)
  · intro hb
    by_contra ha
    exact asH0_not_constant_class ha (hconst hb) hQpow hQ h.1

theorem symTests_commonFrob (hQpow : IsPower p Q) (hQ : 25 ≤ Q) {a b : RatFunc k}
    (ha : ¬IsConstant a) (ht : SymFrobTests p Q a b) :
    ∃ L M : ℕ, a^(p^L) = b^(p^M) := by
  have hb : ¬IsConstant b := fun hb => ha ((symFrobTests_mixed hQpow (by omega) ht).mpr hb)
  rcases asTests_imply_orbit ha hb hQpow hQ ht.1 ht.2 with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact ⟨j,0,by simp⟩
  · exact ⟨0,j,by simp⟩

omit [Finite k] in
theorem nonconstant_ne_zero {x : RatFunc k} (hx : ¬IsConstant x) : x ≠ 0 :=
  fun he => hx ⟨0,by simpa using he⟩

omit [Finite k] [CharP k p] in
theorem nonconstant_frob {x : RatFunc k} (hx : ¬IsConstant x) (n : ℕ) :
    ¬IsConstant (x^(p^n)) := by
  rw [← height_eq_zero_iff,height_pow,mul_eq_zero]
  exact not_or.mpr ⟨pow_ne_zero _ hp.out.ne_zero,fun h => hx ((height_eq_zero_iff _).mp h)⟩

omit [Finite k] in
theorem height_mul_constant {x c : RatFunc k} (hc : IsConstant c) (hcn : c ≠ 0) :
    height (x*c) = height x := by
  have hz := (height_eq_zero_iff _).mpr hc
  obtain ⟨b,rfl⟩ := hc
  have hz' : height ((RatFunc.C b : RatFunc k)⁻¹) = 0 :=
    (height_eq_zero_iff _).mpr ⟨b⁻¹, by simp⟩
  apply le_antisymm (by simpa [hz] using height_mul_le x (RatFunc.C b))
  simpa [hz', hcn] using height_mul_le (x*RatFunc.C b) (RatFunc.C b)⁻¹

theorem Place.val_constant_unit (P : Place k) {x : RatFunc k} (hc : IsConstant x) (h : x ≠ 0) :
    P.val x = 1 := by
  apply le_antisymm (P.regular_constant hc)
  apply (inv_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero P.val).mpr h)))).mp
  rw [← map_inv₀]
  obtain ⟨c,rfl⟩ := hc
  exact P.regular_constant ⟨c⁻¹,by simp⟩

omit [Finite k] in
theorem exists_place_zero {x : RatFunc k} (hx : ¬IsConstant x) : ∃ P : Place k, P.val x < 1 := by
  classical
  have hn := nonconstant_ne_zero hx
  by_cases hdeg : x.num.natDegree = 0
  · refine ⟨none,?_⟩
    change RatFunc.inftyValuation k x < 1
    rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_nonzero k hn,WithZero.exp_lt_one_iff,RatFunc.intDegree,hdeg]
    have hd : x.denom.natDegree ≠ 0 := fun he => hx ((height_eq_zero_iff x).mp (by simp [height,hdeg,he]))
    omega
  · let i := algebraMap k (AlgebraicClosure k)
    have hnum := RatFunc.num_ne_zero hn
    have hmap : (x.num.map i).degree ≠ 0 := by
      rw [degree_map,degree_eq_natDegree hnum]
      simpa using hdeg
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hmap
    have he : aeval t x.num = 0 := by simpa [IsRoot.def,eval_map,aeval_def,i] using ht
    have hB : aeval t x.denom ≠ 0 := by
      intro hb
      obtain ⟨a,b,h⟩ := x.isCoprime_num_denom
      have h₁ := congrArg (aeval t) h
      simp [he,hb] at h₁
    refine ⟨geometricPlace t,?_⟩
    conv_lhs => rw [← x.num_div_denom]
    rw [map_div₀,geometricPlace_unit t hB,div_one,geometricPlace_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    change x.num ∈ Ideal.span {minpoly k t}
    exact Ideal.mem_span_singleton.mpr (minpoly.dvd k t he)

omit [Finite k] [CharP k p] in
theorem equality_exponents_of_nonconstant {u : RatFunc k} (hu : ¬IsConstant u) {L M : ℕ}
    (h : u^(p^L) = u^(p^M)) : L=M := by
  have he := congrArg height h
  simp only [height_pow] at he
  have hn : 0 < height u := Nat.pos_of_ne_zero (fun h₁ => hu ((height_eq_zero_iff _).mp h₁))
  exact (Nat.pow_right_injective hp.out.one_lt) (Nat.mul_right_cancel hn he)

omit [Finite k] [CharP k p] in
theorem equality_exponents_of_value {P : Place k} {u : RatFunc k} (hn : u ≠ 0)
    (hval : P.val u ≠ 1) {L M : ℕ} (h : P.val u ^ (p^L) = P.val u ^ (p^M)) : L=M := by
  have hlog : WithZero.log (P.val u) ≠ 0 := by
    intro hz
    have he := WithZero.exp_log ((map_ne_zero P.val).mpr hn)
    simp [hz] at he
    exact hval he.symm
  have hh := congrArg WithZero.log h
  simp only [WithZero.log_pow,nsmul_eq_mul] at hh
  apply Nat.pow_right_injective hp.out.one_lt
  exact_mod_cast (mul_right_cancel₀ hlog hh)

def DirectedStep (p ℓ Q : ℕ) {k : Type} [Field k] (Φ : BinaryFormula) (a b : RatFunc k) : Prop :=
  SymFrobTests p Q a b ∧ ∃ z : RatFunc k, z*(g Q a)^(epsilon p) = (g Q b)^ℓ ∧ Φ.Holds z a

theorem step_of_orbit {Φ : BinaryFormula} (hΦ : IsPolePredicate p ℓ Φ) {a b : RatFunc k}
    (ha : ¬IsConstant a) (h : FrobOrbit p a b) : DirectedStep p ℓ Q Φ a b := by
  refine ⟨h.asTests Q,?_⟩
  obtain ⟨j,rfl⟩ := h
  let e := p^j*ℓ-epsilon p
  have h₁ : epsilon p ≤ ℓ := by have H := hΦ.prime.two_le; unfold epsilon; split <;> omega
  have he : epsilon p ≤ p^j*ℓ := h₁.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos _))
  refine ⟨(g Q a)^e,?_,hΦ.complete k _ _ ha ?_⟩
  · rw [g_frob (p := p),← pow_mul,← pow_add,Nat.sub_add_cancel he]
  · exact ⟨(X^Q-X)^e,by simp [eval₂_pow,g]⟩

theorem step_implies_orbit {Φ : BinaryFormula} (hΦ : IsPolePredicate p ℓ Φ)
    (hQpow : IsPower p Q) (hQ : 25 ≤ Q) {a b : RatFunc k} (ha : ¬IsConstant a)
    (ht : DirectedStep p ℓ Q Φ a b) : FrobOrbit p a b := by
  obtain ⟨hs,z,hz,hphi⟩ := ht
  have hb : ¬ IsConstant b := fun hb => ha ((symFrobTests_mixed hQpow (by omega) hs).mpr hb)
  rcases asTests_imply_orbit ha hb hQpow hQ hs.1 hs.2 with h|⟨j,rfl⟩
  · exact h
  by_cases hj : j=0
  · simp [hj,FrobOrbit.refl]
  exfalso
  obtain ⟨d,w,hw,_,hsep⟩ := separating_root (p := p) hb
  obtain ⟨P,hr,hpole⟩ := exists_regular_pole_asH0 hQpow (by omega) hw hsep
  have hbval : P.val (g Q b) = WithZero.exp (-(p^d : ℕ) : ℤ) := by
    have h := congrArg Inv.inv hpole.2
    simpa [asH0] using h
  have hreg : P.Regular (b^(p^j)) := by
    rw [Place.Regular,map_pow]
    exact pow_le_one₀ zero_le hr
  have hg : g Q (b^(p^j)) ≠ 0 := by
    intro h
    apply transcendental_of_nonconstant ha
    exact ⟨X^Q-X,FiniteField.X_pow_card_sub_X_ne_zero k (by omega),by simpa [g] using h⟩
  have he : z = (g Q b)^ℓ / (g Q (b^(p^j)))^(epsilon p) := (eq_div_iff (pow_ne_zero _ hg)).mpr hz
  have hdj : d < d+j := by omega
  have hgap := epsilon_power_gap hΦ hdj
  have hnot : ¬ℓ ∣ epsilon p*p^(d+j)-ℓ*p^d := by
    intro h
    apply hΦ.prime.coprime_iff_not_dvd.mp (hΦ.coprime_epsilon_pow (d+j))
    simpa [Nat.sub_add_cancel hgap.le] using dvd_add h (dvd_mul_right ℓ (p^d))
  apply hnot (hΦ.sound k _ _ hphi P hreg _ ⟨Nat.sub_pos_of_lt hgap,?_⟩)
  rw [he,g_frob (p := p),map_div₀,map_pow,map_pow,map_pow,hbval,Nat.cast_sub hgap.le]
  simp only [← WithZero.exp_nsmul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow, pow_add]
  rw [← WithZero.exp_sub]
  congr 1
  ring

omit [Finite k] in
theorem nonconstant_add_one {a : RatFunc k} (ha : ¬IsConstant a) : ¬IsConstant (a+1) := by
  rintro ⟨c,hc⟩
  exact ha ⟨c-1,by rw [map_sub,map_one,←hc]; ring⟩

omit [Finite k] in
theorem nonconstant_mul_const {u a : RatFunc k} (hu : ¬IsConstant u) (ha : IsConstant a)
    (ha₀ : a ≠ 0) : ¬IsConstant (u*a) := by
  intro he
  have hh := (height_eq_zero_iff _).mpr he
  rw [height_mul_constant ha ha₀] at hh
  exact hu ((height_eq_zero_iff _).mp hh)

omit [Finite k] hp [CharP k p] in
private theorem product_exponents {u a : RatFunc k} {n j L M : ℕ}
    (h : (u*a^(p^n))^(p^L) = (u^(p^j)*a)^(p^M)) :
    u^(p^L)*a^(p^(n+L)) = u^(p^(j+M))*a^(p^M) := by
  simpa only [mul_pow,pow_add,pow_mul] using h

theorem impossible_reverse_products (hQpow : IsPower p Q) (hQ : 25 ≤ Q)
    {u b : RatFunc k} (hu : ¬IsConstant u) (hb : ¬IsConstant b) {n j : ℕ} (hn : 0 < n)
    (h₁ : SymFrobTests p Q (u*b^(p^n)) (u^(p^j)*b))
    (h₂ : SymFrobTests p Q (u*(b^(p^n)+1)) (u^(p^j)*(b+1))) : False := by
  obtain ⟨P,hbP⟩ := exists_place_zero hb
  have hu0 := nonconstant_ne_zero hu
  have hb0 := nonconstant_ne_zero hb
  by_cases hP : P.val u = 1
  · have hnc : ¬IsConstant (u*b^(p^n)) := by
      intro hc
      have h1 := P.val_constant_unit hc (mul_ne_zero hu0 (pow_ne_zero _ hb0))
      rw [map_mul,map_pow,hP,one_mul] at h1
      exact (pow_lt_one₀ zero_le hbP (pow_ne_zero _ hp.out.ne_zero)).ne h1
    obtain ⟨L,M,he⟩ := symTests_commonFrob hQpow hQ hnc h₁
    have hm := product_exponents he
    have hh := congrArg P.val hm
    simp only [map_mul,map_pow,hP,one_pow,one_mul] at hh
    have hLM := equality_exponents_of_value hb0 hbP.ne hh
    rw [hLM] at hm
    have huLM := mul_right_cancel₀ (pow_ne_zero _ hb0) hm
    have hjLM := equality_exponents_of_nonconstant hu huLM
    omega
  · let a := b+1
    have ha : ¬IsConstant a := nonconstant_add_one hb
    have ha0 := nonconstant_ne_zero ha
    have haP : P.val a = 1 := by
      change P.val (b+1) = 1
      rw [P.val.map_add_eq_of_lt_right (by simpa using hbP),map_one]
    have he : b^(p^n)+1 = a^(p^n) := by simp [a,add_pow_char_pow]
    rw [he] at h₂
    have hnc : ¬IsConstant (u*a^(p^n)) := by
      intro hc
      have h1 := P.val_constant_unit hc (mul_ne_zero hu0 (pow_ne_zero _ ha0))
      rw [map_mul,map_pow,haP,one_pow,mul_one] at h1
      exact hP h1
    obtain ⟨L,M,he⟩ := symTests_commonFrob hQpow hQ hnc h₂
    have hm := product_exponents he
    have hh := congrArg P.val hm
    simp only [map_mul,map_pow,haP,one_pow,mul_one] at hh
    have hLM := equality_exponents_of_value hu0 hP hh
    rw [hLM] at hm
    have haz := mul_left_cancel₀ (pow_ne_zero _ hu0) hm
    have hjLM := equality_exponents_of_nonconstant ha haz
    omega

theorem simultaneous_tests_imply_orbit (hQpow : IsPower p Q) (hQ : 25 ≤ Q)
    {u a b : RatFunc k} (hu : ¬IsConstant u) (j : ℕ)
    (ht : SymFrobTests p Q a b) (h₁ : SymFrobTests p Q (u*a) (u^(p^j)*b))
    (h₂ : SymFrobTests p Q (u*(a+1)) (u^(p^j)*(b+1))) : FrobOrbit p a b := by
  have hmix := symFrobTests_mixed hQpow (by omega) ht
  by_cases ha : IsConstant a
  · have hb := hmix.mp ha
    by_cases ha₀ : a=0
    · subst a
      by_cases hb₀ : b=0
      · subst b; exact FrobOrbit.refl _ _
      · have hnc := nonconstant_mul_const (nonconstant_frob (p := p) hu j) hb hb₀
        have hc := (symFrobTests_mixed hQpow (by omega) h₁).mp ⟨0,by simp⟩
        contradiction
    have hnc := nonconstant_mul_const hu ha ha₀
    have hncb : ¬IsConstant (u^(p^j)*b) := fun h => hnc ((symFrobTests_mixed hQpow (by omega) h₁).mpr h)
    have hb₀ : b ≠ 0 := fun he => hncb ⟨0,by simp [he]⟩
    obtain ⟨L,M,he⟩ := symTests_commonFrob hQpow hQ hnc h₁
    have hh := congrArg height he
    simp only [height_pow,height_mul_constant ha ha₀,height_mul_constant hb hb₀] at hh
    have hℕ : p^L * height u = p^(j+M)*height u := by
      rw [pow_add]; simpa [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hh
    have huH : 0 < height u := Nat.pos_of_ne_zero (fun h => hu ((height_eq_zero_iff _).mp h))
    have hLM := Nat.pow_right_injective hp.out.one_lt (Nat.mul_right_cancel huH hℕ)
    simp only [mul_pow,← pow_mul,← pow_add] at he
    rw [hLM] at he
    have hab := mul_left_cancel₀ (pow_ne_zero _ (nonconstant_ne_zero hu)) he
    refine ⟨j,?_⟩
    apply iterateFrobenius_inj (RatFunc k) p M
    change b^(p^M) = (a^(p^j))^(p^M)
    rwa [← pow_mul,← pow_add,eq_comm]
  · have hb : ¬IsConstant b := fun hc => ha (hmix.mpr hc)
    rcases asTests_imply_orbit ha hb hQpow hQ ht.1 ht.2 with h|⟨n,rfl⟩
    · exact h
    · by_cases hn : n=0
      · simp [hn,FrobOrbit.refl]
      · exact False.elim (impossible_reverse_products hQpow hQ hu hb (Nat.pos_of_ne_zero hn) h₁ h₂)

end
end Fpt
