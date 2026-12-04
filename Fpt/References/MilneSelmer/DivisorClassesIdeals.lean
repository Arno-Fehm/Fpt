/-
The square-root and principal-ideal arguments adapt work by Michael Stoll.
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Source: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/main/EllipticCurves/Mathlib/FractionalIdeal.lean
-/
import Fpt.References.MilneLocalEuler.SquareClasses
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Fractional ideals and the parity of the normalized valuations. The
argument follows Michael Stoll, `EllipticCurves/Mathlib/FractionalIdeal.lean`
(2026, Apache-2.0). Here the square root is needed only as an existence
statement, so we apply Mathlib's prime factorization directly. -/

namespace Fpt.MilneSelmer
open Fpt.MilneLocalEuler IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors
noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Square classes with even normalized valuations away from a set of primes. -/
abbrev evenOutside (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) : Subgroup (squareClasses K) :=
  IsDedekindDomain.selmerGroup (K := K) (S := S) (n := 2)

/-- The sign convention for the additive valuation is opposite to the
exponent of the prime in the principal fractional ideal. -/
theorem order_principal (v : HeightOneSpectrum R) (u : Kˣ) :
    (v.valuationOfNeZero u).toAdd = - count K v (toPrincipalIdeal R K u) := by
  let t := IsLocalization.sec R⁰ (u : K)
  have hr : (toPrincipalIdeal R K u : FractionalIdeal R⁰ K) =
      spanSingleton R⁰ ((algebraMap R K) (t.2 : R))⁻¹ * (Ideal.span {t.1} : Ideal R) := by
    rw [coe_toPrincipalIdeal, coeIdeal_span_singleton, ← map_mul]
    apply congrArg
    rw [mul_comm, ← div_eq_mul_inv, ← IsFractionRing.mk'_eq_div]
    exact (IsLocalization.mk'_sec (M := R⁰) K (u : K)).symm
  rw [count_well_defined K v (Units.ne_zero _) hr]
  change -(_ : ℤ) - -_ = -(_ - _)
  ring

theorem valuation_mod_two (v : HeightOneSpectrum R) (u : Kˣ) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk u : squareClasses K) = 1 ↔
      (2 : ℤ) ∣ count K v (toPrincipalIdeal R K u) := by
  change ((Int.quotientZMultiplesNatEquivZMod 2)
    (QuotientAddGroup.mk' _ (v.valuationOfNeZero u).toAdd)) = 0 ↔ _
  rw [map_eq_zero_iff _ (Int.quotientZMultiplesNatEquivZMod 2).injective,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff, order_principal]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨-z, by simpa [zsmul_eq_mul, mul_comm] using congrArg Neg.neg hz.symm⟩
  · rintro ⟨z,hz⟩
    exact ⟨-z, by rw [hz]; simp [mul_comm]⟩

/-- A square value in the normalized value group is enough for the local
condition, independently of any chosen square root in the fraction field. -/
theorem valuation_mod_two_of_square (v : HeightOneSpectrum R) (u : Kˣ)
    (h : IsSquare (v.valuation K (u : K))) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk u : squareClasses K) = 1 := by
  obtain ⟨y,hy⟩ := h
  rw [← v.valuationOfNeZero_eq u] at hy
  rcases y with _ | y
  · change some (v.valuationOfNeZero u) = none at hy
    contradiction
  · have hm : v.valuationOfNeZero u = y * y := WithZero.coe_inj.mp hy
    have ha := congrArg Multiplicative.toAdd hm
    rw [order_principal, toAdd_mul] at ha
    exact (valuation_mod_two v u).mpr ⟨-y.toAdd,by omega⟩

/-- On representatives, membership is precisely evenness of the exponents
of all the primes outside the exceptional set. -/
theorem mk_mem_evenOutside (S : Set (HeightOneSpectrum R)) (u : Kˣ) :
    QuotientGroup.mk u ∈ evenOutside K S ↔
      ∀ v ∉ S, (2 : ℤ) ∣ count K v (toPrincipalIdeal R K u) :=
  ⟨fun h v hv => (valuation_mod_two v u).mp (h v hv),
   fun h v hv => (valuation_mod_two v u).mpr (h v hv)⟩

/-- Halving every exponent constructs a square root fractional ideal. -/
theorem ideal_squareRoot (I : (FractionalIdeal R⁰ K)ˣ)
    (h : ∀ v : HeightOneSpectrum R, (2 : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ, J ^ 2 = I := by
  classical
  let d : HeightOneSpectrum R →₀ ℤ := Finsupp.ofSupportFinite (fun v => count K v I)
    (finite_factors (I : FractionalIdeal R⁰ K))
  let half := d.mapRange (· / 2) (by decide)
  let J : FractionalIdeal R⁰ K := half.prod (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n)
  have hJ : J ≠ 0 := Finsupp.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
  refine ⟨Units.mk0 J hJ, Units.ext ?_⟩
  change J ^ 2 = (I : FractionalIdeal R⁰ K)
  rw [← finprod_heightOneSpectrum_factorization' K (pow_ne_zero 2 hJ),
    ← finprod_heightOneSpectrum_factorization' K I.ne_zero]
  apply finprod_congr
  intro v
  apply congrArg
  rw [count_pow, count_finsuppProd]
  change 2 * (count K v I / 2) = count K v I
  exact Int.mul_ediv_cancel' (h v)

/-- The kernel of the principal fractional ideal map consists of ground-ring units. -/
theorem principal_eq_one (u : Kˣ) (hu : toPrincipalIdeal R K u = 1) :
    ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  have integral (x : Kˣ) (hx : toPrincipalIdeal R K x = 1) :
      ∃ r : R, algebraMap R K r = x := by
    apply (mem_one_iff R⁰).mp
    rw [← show (spanSingleton R⁰ (x : K) : FractionalIdeal R⁰ K) = 1 from
      (toPrincipalIdeal_eq_iff.mp hx)]
    exact mem_spanSingleton_self _ _
  obtain ⟨r,hr⟩ := integral u hu
  obtain ⟨s,hs⟩ := integral u⁻¹ (by rw [map_inv,hu,inv_one])
  have hrs : r*s = 1 := IsFractionRing.injective R K (by rw [map_mul, hr, hs, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
  exact ⟨⟨r,s,hrs, (mul_comm s r).trans hrs⟩, Units.ext hr⟩

/-- A trivial class provides an actual generator in the fraction field. -/
theorem exists_generator (I : (FractionalIdeal R⁰ K)ˣ) (hI : ClassGroup.mk K I = 1) :
    ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  apply (mem_principal_ideals_iff).mpr
  obtain ⟨x,hx⟩ := (FractionalIdeal.isPrincipal_iff _).mp (ClassGroup.mk_eq_one_iff.mp hI)
  exact ⟨x,hx.symm⟩

end
end Fpt.MilneSelmer
