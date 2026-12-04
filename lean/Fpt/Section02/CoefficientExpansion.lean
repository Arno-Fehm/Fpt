import Fpt.Section01.FiniteDescent
import Fpt.References.Daans
import Fpt.References.LidlNiederreiter
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Algebra behind (2.10). A finite coefficient field provides a common
denominator over the smaller field. This proof uses two coinciding powers of T
modulo the given denominator and works even for inseparable denominators. -/
namespace Fpt
open Polynomial
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- Expand the coefficients of a polynomial in a finite basis. -/
theorem expandPolynomial {ι : Type} [Fintype ι] (b : Module.Basis ι k L) (f : Polynomial L) :
    ∃ a : ι → Polynomial k, f = ∑ j, C (b j) * (a j).map (algebraMap k L) := by
  classical
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨c, hc⟩ := hg
    exact ⟨fun j => a j + c j, by simp [Polynomial.map_add, mul_add, Finset.sum_add_distrib, ha, hc]⟩
  | monomial n x =>
    refine ⟨fun j => monomial n (b.repr x j), ?_⟩
    ext d
    by_cases h : n = d
    · subst d
      simpa [finsetSum_coeff, coeff_monomial, coeff_C_mul, Algebra.smul_def, mul_comm] using
        (b.sum_repr x).symm
    · simp [coeff_monomial, h]

/-- Clear denominators of any element of L(T) with a polynomial over k. -/
theorem commonDenominator [Finite L] (q : Polynomial L) (hq : q ≠ 0) :
    ∃ s : Polynomial k, s ≠ 0 ∧ q ∣ s.map (algebraMap k L) := by
  classical
  let : Finite (AdjoinRoot q) := Finite.of_equiv _ (AdjoinRoot.powerBasisAux hq).equivFun.symm.toEquiv
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (AdjoinRoot.root q) ^ n)
  refine ⟨X ^ m - X ^ n, ?_, ?_⟩
  · intro hh
    apply hne
    simpa using congrArg natDegree (sub_eq_zero.mp hh)
  · apply AdjoinRoot.mk_eq_zero.mp
    simpa [AdjoinRoot.mk_X] using sub_eq_zero.mpr he

/-- The same constant basis spans L(T) over k(T), constructively clearing one
common denominator before expanding coefficients. -/
theorem expandRational [Finite L] {ι : Type} [Fintype ι] (b : Module.Basis ι k L) (r : RatFunc L) :
    ∃ a : ι → RatFunc k, r = ∑ j, RatFunc.C (b j) * liftConstants (algebraMap k L) (a j) := by
  classical
  obtain ⟨s, hs, d, hd⟩ := commonDenominator (k := k) r.denom r.denom_ne_zero
  obtain ⟨a, ha⟩ := expandPolynomial b (r.num * d)
  have hd' : d ≠ 0 := by intro hz; simp [hz] at hd; exact hs hd
  refine ⟨fun j => (algebraMap (Polynomial k) (RatFunc k) (a j)) /
      (algebraMap (Polynomial k) (RatFunc k) s), ?_⟩
  simp only [map_div₀, liftConstants_poly]
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  have he := congrArg (algebraMap (Polynomial L) (RatFunc L)) ha
  simp only [map_sum, map_mul, RatFunc.algebraMap_C] at he
  rw [← he, ← div_eq_mul_inv, hd, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hd'),
    RatFunc.num_div_denom]

theorem asEquivalent_sum {p : ℕ} {R : Type*} [CommRing R] [Fact p.Prime] [CharP R p]
    {ι : Type*} (s : Finset ι) (a b : ι → R) (h : ∀ j ∈ s, asEquivalent p (a j) (b j)) :
    asEquivalent p (∑ j ∈ s, a j) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using asEquivalent_refl (p := p) (0 : R)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact asEquivalent_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Equation (2.10), valid also in a polynomial ring, where the telescoping
Artin–Schreier witness is then itself a polynomial. -/
theorem inverseFrobeniusCompression {p m : ℕ} {R : Type*} [CommRing R] [Fact p.Prime]
    [CharP R p] (β : R) (b r : Fin m → R) (hb : ∀ j, b j ^ (p ^ (j : ℕ)) = β) :
    asEquivalent p (∑ j, b j * r j) (β * ∑ j, r j ^ (p ^ (j : ℕ))) := by
  rw [Finset.mul_sum]
  apply asEquivalent_sum
  intro j _
  simpa [mul_pow, hb] using (asEquivalent_symm (asEquivalent_frob_pow (p := p) (b j * r j) j.val))

/-- Compress any list of rational functions using the same prescribed basis. -/
theorem compressWithNormalCoordinates (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Finite L]
    [Algebra (ZMod p) L] [CharP L p] {m : ℕ}
    (β : L) (b : Module.Basis (Fin m) (ZMod p) L) (hb : ∀ j, b j ^ (p ^ (j : ℕ)) = β) :
      (∀ f : RatFunc L, ∃ r : RatFunc (ZMod p),
        asEquivalent p f (RatFunc.C β * liftConstants (algebraMap (ZMod p) L) r)) ∧
      (∀ f : Polynomial L, ∃ r : Polynomial (ZMod p),
        asEquivalent p f (C β * r.map (algebraMap (ZMod p) L))) := by
  classical
  constructor
  · intro f
    obtain ⟨a, ha⟩ := expandRational b f
    refine ⟨∑ j, a j ^ (p ^ (j : ℕ)), ?_⟩
    rw [ha, map_sum]
    simp only [map_pow]
    apply inverseFrobeniusCompression
    intro j
    rw [← map_pow, hb]
  · intro f
    obtain ⟨a, ha⟩ := expandPolynomial b f
    refine ⟨∑ j, a j ^ (p ^ (j : ℕ)), ?_⟩
    rw [ha, Polynomial.map_sum]
    simp only [Polynomial.map_pow]
    apply inverseFrobeniusCompression
    intro j
    rw [← map_pow, hb]

/-- Equation (2.10) for both the rational function field and its polynomial
ring. Polynomial expressions have polynomial Artin–Schreier witnesses. -/
theorem normalCoefficientReduction (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Finite L]
    [Algebra (ZMod p) L] [CharP L p] :
    ∃ β : L,
      (∀ f : RatFunc L, ∃ r : RatFunc (ZMod p),
        asEquivalent p f (RatFunc.C β * liftConstants (algebraMap (ZMod p) L) r)) ∧
      (∀ f : Polynomial L, ∃ r : Polynomial (ZMod p),
        asEquivalent p f (C β * r.map (algebraMap (ZMod p) L))) := by
  obtain ⟨β,b,hb⟩ := exists_inverseFrobeniusBasis (ZMod p) L
  simp only [ZMod.card] at hb
  exact ⟨β,compressWithNormalCoordinates p L β b hb⟩

end
end Fpt
