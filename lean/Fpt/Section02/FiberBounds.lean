import Fpt.References.DaansOrbit
import Fpt.Section01.Statements

/-! The two counting estimates behind the depth and height predicates. We
count finite geometric points away from the exceptional fiber at infinity.
This loses one target value and is sufficient for the manuscript's Q ≥ 25.
Every contradiction uses a normalized closed place of the original field. -/
namespace Fpt
open Polynomial
noncomputable section
variable {k : Type} [Field k] [Finite k] {p ℓ Q : ℕ} [hp : Fact p.Prime] [CharP k p]
variable {Φ : BinaryFormula}

omit [Finite k] in
theorem gNumerator_degree (u : RatFunc k) (q : ℕ) :
    (gNumerator u.num u.denom q).natDegree ≤ (q+1)*height u := by
  have hA : u.num.natDegree ≤ height u := Nat.le_max_left _ _
  have hB : u.denom.natDegree ≤ height u := Nat.le_max_right _ _
  rw [Nat.add_mul,one_mul]
  apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · apply natDegree_mul_le.trans
    rw [natDegree_pow]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hA) hB
  · apply natDegree_mul_le.trans
    rw [natDegree_pow,Nat.add_comm (q*height u)]
    exact Nat.add_le_add hA (Nat.mul_le_mul_left _ hB)

omit [Finite k] in
theorem gNumerator_ne_zero {u : RatFunc k} (hu : ¬IsConstant u) {q : ℕ} (hq : 1 < q) :
    gNumerator u.num u.denom q ≠ 0 := by
  intro hz
  have hfrac := g_eq_from_fraction u.num u.denom q u.denom_ne_zero
  rw [RatFunc.num_div_denom,hz,map_zero,zero_div] at hfrac
  apply transcendental_of_nonconstant hu
  exact ⟨X^q-X,FiniteField.X_pow_card_sub_X_ne_zero k hq,by simpa [g] using hfrac⟩

theorem separating_nonconstant {u : RatFunc k} (hs : ¬HasRootAtDepth p u 1) : ¬IsConstant u := by
  rintro ⟨c,rfl⟩
  obtain ⟨b,hb⟩ := surjective_frobenius k p c
  change b^p = c at hb
  exact hs ⟨RatFunc.C b,by simpa only [pow_one,← map_pow] using congrArg RatFunc.C hb⟩

omit [Finite k] in
theorem valuation_g_at_geometric_point {L : Type*} [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (t : L) {u : RatFunc k} {q : ℕ} (hB : aeval t u.denom ≠ 0) :
    (geometricPlace t : Place k).val (g q u) =
      (geometricPlace t : Place k).val (algebraMap _ _ (gNumerator u.num u.denom q)) := by
  have hr := g_eq_from_fraction u.num u.denom q u.denom_ne_zero
  rw [RatFunc.num_div_denom] at hr
  rw [hr,map_div₀,map_pow,geometricPlace_unit t hB,one_pow,div_one]

theorem first_fiber_bound (hΦ : IsPolePredicate p ℓ Φ) {x₀ u₀ : RatFunc k}
    (hx : ¬HasRootAtDepth p x₀ 1) (hu : ¬IsConstant u₀)
    {s b d q n : ℕ} (hs : 0 < s) (hq : 1 < q)
    (hguard : Φ.Holds ((g q (u₀^(p^d)))^n / g (p^s) (x₀^(p^b))) (u₀^(p^d))) :
    (p^s-1)*height x₀ ≤ (q+2)*height u₀ + 4*height x₀ := by
  by_contra! hn
  let S := u₀.denom*gNumerator u₀.num u₀.denom q
  have hS : S ≠ 0 := mul_ne_zero u₀.denom_ne_zero (gNumerator_ne_zero hu hq)
  have hSd : S.natDegree ≤ (q+2)*height u₀ := by
    apply natDegree_mul_le.trans
    have hh := Nat.add_le_add (show u₀.denom.natDegree ≤ height u₀ from Nat.le_max_right _ _)
      (gNumerator_degree u₀ q)
    nlinarith
  have hx' : ∀ z : RatFunc k, z^p ≠ x₀ := fun z he => hx ⟨z,by simpa using he⟩
  have hW : (ProjectiveLine.wronskian x₀.num x₀.denom).natDegree < 2*height x₀ :=
    ProjectiveLine.affineWronskian_degree (wronskian_ne_zero_of_no_pth_root hx')
  obtain ⟨t,hD,hD',hB,hav⟩ := simple_geometric_g_zero_outside hx' s hs hS (by omega)
  have ha : aeval t u₀.denom ≠ 0 ∧ aeval t (gNumerator u₀.num u₀.denom q) ≠ 0 := by
    simpa [S] using hav
  let P : Place k := geometricPlace t
  have hxu : P.val (g (p^s) x₀) = WithZero.exp (-1 : ℤ) :=
    (valuation_g_at_geometric_point t hB).trans (geometricPlace_simple t hD hD')
  have huu : P.val (g q u₀) = 1 :=
    (valuation_g_at_geometric_point t ha.1).trans (geometricPlace_unit t ha.2)
  have hreg : P.Regular (u₀^p^d) := by
    rw [Place.Regular,map_pow]
    exact pow_le_one₀ zero_le (geometricPlace_regular t ha.1)
  apply hΦ.prime.coprime_iff_not_dvd.mp (hΦ.coprime.pow_right b)
    (hΦ.sound k _ _ hguard P hreg _ ⟨pow_pos hp.out.pos _,?_⟩)
  rw [g_frob (p := p),g_frob (p := p),map_div₀,map_pow,map_pow,map_pow,huu,hxu]
  simp

theorem IsPolePredicate.epsilon_p_gt (hΦ : IsPolePredicate p ℓ Φ) : ℓ < epsilon p*p := by
  have h := hΦ.modulus
  by_cases h₂ : p=2 <;> simp [epsilon,h₂] at h ⊢ <;> omega

theorem IsPolePredicate.coprime_epsilon_pow (hΦ : IsPolePredicate p ℓ Φ) (d : ℕ) :
    ℓ.Coprime (epsilon p * p^d) := by
  apply Nat.Coprime.mul_right _ (hΦ.coprime.pow_right _)
  by_cases h₂ : p=2
  · simpa [epsilon,h₂] using hΦ.coprime
  · simp [epsilon,h₂]

theorem epsilon_power_gap (hΦ : IsPolePredicate p ℓ Φ) {b d : ℕ} (hbd : b < d) :
    ℓ*p^b < epsilon p*p^d := by
  have h := Nat.mul_lt_mul_of_pos_right hΦ.epsilon_p_gt (pow_pos hp.out.pos b)
  have hle := Nat.pow_le_pow_right hp.out.pos (show b+1 ≤ d by omega)
  rw [pow_succ'] at hle
  exact (by simpa [Nat.mul_assoc] using h : ℓ*p^b < epsilon p*(p*p^b)).trans_le
    (Nat.mul_le_mul_left _ hle)

theorem second_fiber_bound (hΦ : IsPolePredicate p ℓ Φ) {x₀ u₀ : RatFunc k}
    (hx : ¬HasRootAtDepth p x₀ 1) (hu : ¬HasRootAtDepth p u₀ 1)
    {a r b d : ℕ} (ha : 0 < a) (hr : 0 < r) (hbd : b < d)
    (hguard : Φ.Holds ((g (p^r) (x₀^(p^b)))^ℓ /
        (g (p^a) (u₀^(p^d)))^(epsilon p)) (u₀^(p^d))) :
    (p^a-1)*height u₀ ≤ 3*height x₀ + 4*height u₀ := by
  by_contra! hn
  let W := ProjectiveLine.wronskian x₀.num x₀.denom
  let S := x₀.denom*W
  have hx' : ∀ z : RatFunc k, z^p ≠ x₀ := fun z he => hx ⟨z,by simpa using he⟩
  have hu' : ∀ z : RatFunc k, z^p ≠ u₀ := fun z he => hu ⟨z,by simpa using he⟩
  have hW := wronskian_ne_zero_of_no_pth_root hx'
  have hS : S ≠ 0 := mul_ne_zero x₀.denom_ne_zero hW
  have hWdeg : W.natDegree < 2*height x₀ := ProjectiveLine.affineWronskian_degree hW
  have hSd : S.natDegree ≤ 3*height x₀ := by
    apply natDegree_mul_le.trans
    have hB : x₀.denom.natDegree ≤ height x₀ := Nat.le_max_right _ _
    omega
  have hWu : (ProjectiveLine.wronskian u₀.num u₀.denom).natDegree < 2*height u₀ :=
    ProjectiveLine.affineWronskian_degree (wronskian_ne_zero_of_no_pth_root hu')
  obtain ⟨t,hD,hD',hB,hav⟩ := simple_geometric_g_zero_outside hu' a ha hS (by omega)
  have haW : aeval t x₀.denom ≠ 0 ∧ aeval t W ≠ 0 := by simpa [S] using hav
  let P : Place k := geometricPlace t
  have huu : P.val (g (p^a) u₀) = WithZero.exp (-1 : ℤ) :=
    (valuation_g_at_geometric_point t hB).trans (geometricPlace_simple t hD hD')
  have hreg : P.Regular (u₀^p^d) := by
    rw [Place.Regular,map_pow]
    exact pow_le_one₀ zero_le (geometricPlace_regular t hB)
  have hcast : (↑(p^r) : Polynomial k) = 0 := by rw [Nat.cast_pow,CharP.cast_eq_zero,zero_pow hr.ne']
  have hxu : P.val (g (p^r) x₀) = 1 ∨ P.val (g (p^r) x₀) = WithZero.exp (-1 : ℤ) := by
    rw [valuation_g_at_geometric_point t haW.1]
    by_cases hd : aeval t (gNumerator x₀.num x₀.denom (p^r)) = 0
    · exact Or.inr (geometricPlace_simple t hd (gNumerator_derivative_at hcast t hd haW.1 haW.2))
    · exact Or.inl (geometricPlace_unit t hd)
  have hcop := hΦ.prime.coprime_iff_not_dvd.mp (hΦ.coprime_epsilon_pow d)
  rcases hxu with hf|hf
  · apply hcop (hΦ.sound k _ _ hguard P hreg _ ⟨Nat.mul_pos (by unfold epsilon; split <;> omega)
      (pow_pos hp.out.pos _),?_⟩)
    rw [g_frob (p := p),g_frob (p := p),map_div₀,map_pow,map_pow,map_pow,map_pow,hf,huu]
    simp
  · have hg := epsilon_power_gap hΦ hbd
    have hnot : ¬ ℓ ∣ epsilon p*p^d-ℓ*p^b := by
      intro hh
      apply hcop
      simpa [Nat.sub_add_cancel hg.le] using dvd_add hh (dvd_mul_right ℓ (p^b))
    apply hnot (hΦ.sound k _ _ hguard P hreg _ ⟨Nat.sub_pos_of_lt hg,?_⟩)
    rw [g_frob (p := p),g_frob (p := p),map_div₀,map_pow,map_pow,map_pow,map_pow,hf,huu,
      Nat.cast_sub hg.le]
    simp only [← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_mul,Nat.cast_pow]
    rw [← WithZero.exp_sub]
    congr 1
    ring

end
end Fpt
