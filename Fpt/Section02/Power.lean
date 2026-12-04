import Fpt.Section02.Arithmetic
import Fpt.Section02.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-! Section 2.5. Synchronizing Frobenius powers and the formula for
ordinary powers of the two bases (g_Q(u)) and (1+g_Q(u)). -/

namespace Fpt.Power
open MvPolynomial
noncomputable section

/-- The free variables are (s,s',z,u); `E` translates (p^n=m),
and `F` is the directed Frobenius relation on its first two variables. -/
def sync (Q : ℕ) (E F : EFormula (Fin 3)) : EFormula (Fin 4) :=
  let s : Term (Fin 4 ⊕ Fin 1) := X (.inl 0)
  let s' : Term (Fin 4 ⊕ Fin 1) := X (.inl 1)
  let z : Term (Fin 4 ⊕ Fin 1) := X (.inl 2)
  let u : Term (Fin 4 ⊕ Fin 1) := X (.inl 3)
  let γ := u^Q-u
  let γ' : Term (Fin 4 ⊕ Fin 1) := X (.inr 0)
  let frob := fun a b => F.call ![a,b,u]
  ((E.call ![z,γ',u]).conj ((frob γ γ').conj ((frob s s').conj
    ((frob (s*γ) (s'*γ')).conj (frob (s*(γ-1)) (s'*(γ'-1))))))).quantify

/-- Nine existential witnesses, in the order (c,i,j,a,a',b_1,b_2,x_1,x_2).
`R` is the translation of the arithmetic size inequalities. -/
def power (ℓ : ℕ) (R : EFormula (Fin 5)) (Bound : EFormula (Fin 3))
    (P : EFormula (Fin 4)) (Φ : BinaryFormula) : EFormula (Fin 4) :=
  let free := fun i : Fin 4 => (X (.inl i) : Term (Fin 4 ⊕ Fin 9))
  let w := fun i : Fin 9 => (X (.inr i) : Term (Fin 4 ⊕ Fin 9))
  let b := free 0
  let b' := free 1
  let z := free 2
  let u := free 3
  let c := w 0
  let i := w 1
  let j := w 2
  let a := w 3
  let a' := w 4
  let b₁ := w 5
  let b₂ := w 6
  let x₁ := w 7
  let x₂ := w 8
  let check := fun s t e => P.call ![s,t,e,u]
  (Arithmetic.allFin 10 ![EFormula.atom (b*a') (a*b₁), R.call ![z,c,i,j,u],
    Bound.call ![b',u,c], check a a' i, check b b₁ j, check b b₂ i,
    EFormula.atom ((b₂-b)*x₁) ((b'-a)^ℓ), Φ.call ![x₁,u],
    EFormula.atom ((b-1)*x₂) (b'-1), Φ.call ![x₂,u]]).quantify

variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem power_iff (ℓ : ℕ) (R : EFormula (Fin 5)) (Bound : EFormula (Fin 3))
    (P : EFormula (Fin 4)) (Φ : BinaryFormula) (b b' z u : K) :
    (power ℓ R Bound P Φ).Realize ![b,b',z,u] ↔ ∃ c i j a a' b₁ b₂ x₁ x₂ : K,
    b*a'=a*b₁ ∧ R.Realize ![z,c,i,j,u] ∧ Bound.Realize ![b',u,c] ∧
    P.Realize ![a,a',i,u] ∧ P.Realize ![b,b₁,j,u] ∧ P.Realize ![b,b₂,i,u] ∧
    (b₂-b)*x₁ = (b'-a)^ℓ ∧ Φ.Holds x₁ u ∧ (b-1)*x₂=b'-1 ∧ Φ.Holds x₂ u := by
  unfold power
  rw [EFormula.realize_quantify]
  simp only [Fin.exists_fin_succ_pi,Fin.exists_fin_zero_pi,Arithmetic.allFin,
    Matrix.cons_val_zero,Matrix.cons_val_succ,EFormula.realize_conj,EFormula.realize_atom,
    EFormula.realize_call,Arithmetic.eval_vecCons,Arithmetic.eval_vecEmpty,BinaryFormula.Holds]
  simp

theorem sync_realize (Q : ℕ) (E F : EFormula (Fin 3)) (s s' z u : K) :
    (sync Q E F).Realize ![s,s',z,u] ↔ ∃ t : K,
    E.Realize ![z,t,u] ∧ F.Realize ![g Q u,t,u] ∧ F.Realize ![s,s',u] ∧
    F.Realize ![s*g Q u,s'*t,u] ∧ F.Realize ![s*(g Q u-1),s'*(t-1),u] := by
  unfold sync
  rw [EFormula.realize_quantify, Fin.exists_fin_succ_pi]
  simp only [EFormula.realize_conj, realize_triple, Fin.exists_fin_zero_pi]
  simp [g]

/-- A single place where (γ) vanishes synchronizes the four exponents.
The theorem works equally for constants and nonconstants (s). -/
theorem synchronize (ν : Valuation K Γ) {γ s s' : K} {i j k l : ℕ}
    (hj : 0 < j) (hi : 0 < i)
    (hγ₀ : 0 < ν γ) (hγ₁ : ν γ ≠ 1) (hreg : ν (γ-1) = 1)
    (hinj : Function.Injective (fun m : ℕ => (γ-1)^m))
    (hs : s' = s^j) (hm : s' * γ^i = (s*γ)^k)
    (hm' : s' * (γ-1)^i = (s*(γ-1))^l) : s' = s^i := by
  subst s'
  by_cases hs₀ : s = 0
  · simp [hs₀, Nat.ne_of_gt hj, Nat.ne_of_gt hi]
  have hγ : γ ≠ 0 := fun h => by simp [h] at hγ₀
  rw [mul_pow] at hm hm'
  by_cases hval : ν s = 1
  · have hev := congrArg ν hm
    simp only [map_mul, map_pow, hval, one_pow, one_mul] at hev
    have hik := pow_right_injective₀ hγ₀ hγ₁ hev
    subst k
    exact mul_right_cancel₀ (pow_ne_zero _ hγ) hm
  · have hev := congrArg ν hm'
    simp only [map_mul, map_pow, hreg, one_pow, mul_one] at hev
    have hv₀ : 0 < ν s := by simpa [pos_iff_ne_zero] using hs₀
    have hjl := pow_right_injective₀ hv₀ hval hev
    subst l
    have hil := hinj (mul_left_cancel₀ (pow_ne_zero _ hs₀) hm')
    rw [hil]

/-- A transcendental parameter has distinct nonnegative powers. -/
theorem injective_pow_of_transcendental (k : Type*) [Field k] [Algebra k K]
    {t : K} (ht : Transcendental k t) : Function.Injective (fun m : ℕ => t^m) := by
  intro m n h
  have he : Polynomial.aeval t ((Polynomial.X : Polynomial k)^m) =
      Polynomial.aeval t ((Polynomial.X : Polynomial k)^n) := by simpa using h
  have hh := (transcendental_iff_injective.mp ht) he
  simpa using congrArg Polynomial.natDegree hh

/-- Both product conditions hold on the canonical synchronized tuple. -/
theorem sync_products (p : ℕ) [Fact p.Prime] [CharP K p] (γ s : K) (n : ℕ) :
    s^(p^n)*γ^(p^n) = (s*γ)^(p^n) ∧
    s^(p^n)*(γ^(p^n)-1) = (s*(γ-1))^(p^n) := by
  constructor
  · exact (mul_pow ..).symm
  · simp [mul_pow, sub_pow_char_pow]

theorem sync_sound {p Q n : ℕ} [hp : Fact p.Prime] [CharP K p]
    (E F : EFormula (Fin 3)) (ν : Valuation K Γ) (s s' z u : K)
    (hγ₀ : 0 < ν (g Q u)) (hγ₁ : ν (g Q u) ≠ 1) (hreg : ν (g Q u-1) = 1)
    (hinj : Function.Injective (fun m : ℕ => (g Q u-1)^m))
    (hE : ∀ t, E.Realize ![z,t,u] → ν t = ν (g Q u)^(p^n))
    (hF : ∀ x y, F.Realize ![x,y,u] → ∃ j : ℕ, y = x^(p^j)) :
    (sync Q E F).Realize ![s,s',z,u] → s' = s^(p^n) := by
  intro h
  obtain ⟨t, ht, ht', hs, hm, hm'⟩ := (sync_realize ..).mp h
  obtain ⟨i, rfl⟩ := hF _ _ ht'
  obtain ⟨j, hj⟩ := hF _ _ hs
  obtain ⟨k, hk⟩ := hF _ _ hm
  obtain ⟨l, hl⟩ := hF _ _ hm'
  have he := hE _ ht
  rw [map_pow] at he
  have hin := pow_right_injective₀ hγ₀ hγ₁ he
  have hpi : 0 < p^i := pow_pos hp.out.pos _
  rw [← hin]
  apply synchronize ν (pow_pos hp.out.pos j) hpi hγ₀ hγ₁ hreg hinj hj hk
  simpa [sub_pow_char_pow] using hl

theorem sync_complete {p Q : ℕ} [Fact p.Prime] [CharP K p]
    (E F : EFormula (Fin 3)) (s u : K) (n : ℕ)
    (hE : E.Realize ![(g Q u)^n,(g Q u)^(p^n),u])
    (hF : ∀ x : K, ∀ j : ℕ, F.Realize ![x,x^(p^j),u]) :
    (sync Q E F).Realize ![s,s^(p^n),(g Q u)^n,u] := by
  apply (sync_realize ..).mpr
  obtain ⟨hm,hm'⟩ := sync_products p (g Q u) s n
  exact ⟨_,hE,hF _ n,hF _ n,hm.symm ▸ hF _ n,hm'.symm ▸ hF _ n⟩

/-- The geometric sum defining the auxiliary witness (a=b^H). -/
def H (B n : ℕ) := ∑ i ∈ Finset.range n, B^i

theorem exponent_balance (B n : ℕ) : 1 + B * H B n = H B n + B^n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    simp only [H, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.mul_add, ← Nat.add_assoc, ih]
    ring

theorem power_balance (b : K) (B n : ℕ) :
    b * (b^(H B n))^B = b^(H B n) * b^(B^n) := by
  rw [← pow_mul, Nat.mul_comm, ← pow_succ', ← pow_add]
  congr 1
  simpa [Nat.add_comm 1] using exponent_balance B n

/-- The polynomial-valued witness of ((b-1)x_2=b^n-1). -/
theorem geometric_witness (b : K) (n : ℕ) :
    (b-1)*(∑ i ∈ Finset.range n, b^i) = b^n-1 := by
  rw [mul_comm, geom_sum_mul]

/-- Modulo (b^B-b) every (B^i)-th power of (b) equals (b).
This gives the polynomial-valued witness for the first pole test. -/
theorem frobenius_difference_dvd {R : Type*} [CommRing R] (b : R) (B n : ℕ) :
    b^B-b ∣ b^n-b^(H B n) := by
  let I : Ideal R := Ideal.span {b^B-b}
  let π := Ideal.Quotient.mk I
  have hfix : (π b)^B=π b := by
    rw [← map_pow]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mpr (Ideal.mem_span_singleton_self _)
  have hiter (i : ℕ) : (π b)^(B^i)=π b := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,pow_mul,ih,hfix]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp
  change π _ = π _
  simp only [map_pow,map_prod,H,← Finset.prod_pow_eq_pow_sum,hiter,Finset.prod_const,
    Finset.card_range]

/-- The equation (ba'=ab_1) determines (a) up to a (B)-fixed scalar,
including the zero solution. -/
theorem scalar_of_balance {b a : K} (hb : b ≠ 0) {B n : ℕ}
    (h : b*a^B = a*b^(B^n)) : ∃ ζ : K, ζ^B=ζ ∧ a=ζ*b^(H B n) := by
  let c := b^(H B n)
  have hc : c ≠ 0 := pow_ne_zero _ hb
  have hc' : b*c^B=c*b^(B^n) := power_balance b B n
  have hac : a^B*c=a*c^B := by
    apply mul_left_cancel₀ hb
    calc
      b*(a^B*c)=(b*a^B)*c := (mul_assoc ..).symm
      _ = (a*b^(B^n))*c := by rw [h]
      _ = a*(c*b^(B^n)) := by ring
      _ = a*(b*c^B) := by rw [hc']
      _ = b*(a*c^B) := by ring
  refine ⟨a/c,?_,(div_mul_cancel₀ _ hc).symm⟩
  rw [div_pow]
  exact (div_eq_div_iff (pow_ne_zero _ hc) hc).mpr hac

variable {p ℓ : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

/-- Local pole test used both in the power predicate and in the first
coefficient test. Positive valuation of the denominator forces the error
to vanish at the same place. -/
theorem residue_agreement {Φ : BinaryFormula} (hΦ : IsPolePredicate p ℓ Φ) (P : Place k)
    {u den err witness : RatFunc k} (hreg : P.Regular u) (hpass : Φ.Holds witness u)
    {D : ℕ} (hD : 0 < D) (hcop : ¬ℓ ∣ D)
    (hden : P.val den = WithZero.exp (-(D:ℤ))) (he : den*witness=err^ℓ) :
    P.val err < 1 := by
  by_contra! h
  have hνerr : P.val err ≠ 0 := fun hz => by simp [hz] at h
  have hden₀ : den ≠ 0 := fun hz => WithZero.exp_ne_zero (hden.symm.trans (hz ▸ map_zero _))
  let L := WithZero.log (P.val err)
  have hL : P.val err = WithZero.exp L := (WithZero.exp_log hνerr).symm
  have hpos : 0 ≤ L := WithZero.one_le_exp_iff.mp (hL ▸ h)
  let m := ℓ*L.toNat+D
  have hm : P.PoleOfOrder witness m := by
    refine ⟨Nat.add_pos_right _ hD,?_⟩
    have hdiv : witness=err^ℓ/den := (eq_div_iff hden₀).mpr (by rw [mul_comm,he])
    rw [hdiv,map_div₀,map_pow,hL,hden,← WithZero.exp_nsmul,← WithZero.exp_sub,WithZero.exp_inj]
    change (ℓ:ℤ)*L - -(D:ℤ) = (m:ℤ)
    simp [m,Int.toNat_of_nonneg hpos]
  have hd := hΦ.sound k _ _ hpass P hreg _ hm
  exact hcop ((Nat.dvd_add_right (dvd_mul_right ℓ L.toNat)).mp hd)

end
end Fpt.Power
