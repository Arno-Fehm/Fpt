import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Valuation.Integral

/-! A valuation centered at a height-one prime has the same units as
the normalized prime valuation. In a finite Galois extension, conjugating
one valuation realizes each of the primes above its center. -/
namespace Fpt.MilneSelmer
noncomputable section
open IsDedekindDomain

variable {R L Γ : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
  [IsFractionRing R L] [LinearOrderedCommGroupWithZero Γ]

/-- Recognize the center using integral elements of the affine model. -/
structure Centered (w : HeightOneSpectrum R) (v : Valuation L Γ) : Prop where
  integral (z : R) : v (algebraMap R L z) ≤ 1
  small (z : R) : v (algebraMap R L z) < 1 ↔ z ∈ w.asIdeal

variable {w : HeightOneSpectrum R} {v : Valuation L Γ}

theorem Centered.small_of_adic_small (h : Centered w v) (x : L) (hx : w.valuation L x < 1) :
    v x < 1 := by
  obtain ⟨n,d,eqn⟩ := w.exists_primeCompl_mul_eq_of_integer x hx.le
  have hd : w.intValuation (d:R) = 1 := (w.intValuation_eq_one_iff_mem_primeCompl d).mpr d.property
  have dval : w.valuation L (algebraMap R L (d:R)) = 1 :=
    (w.valuation_of_algebraMap (K:=L) (d:R)).trans hd
  have hn : n ∈ w.asIdeal := (w.valuation_lt_one_iff_mem (K:=L) n).mp (by
    change w.valuation L (algebraMap R L n) < 1
    rw [← eqn, map_mul, dval, mul_one]
    exact hx)
  have dunit : v (algebraMap R L (d:R)) = 1 := eq_of_le_of_not_lt (h.integral d)
    (fun hs => d.property ((h.small d).mp hs))
  have e := congrArg v eqn
  rw [map_mul, dunit, mul_one] at e
  exact e.trans_lt ((h.small n).mpr hn)

theorem Centered.adic_unit_of_unit (h : Centered w v) {x : L} (hx : v x = 1) : w.valuation L x = 1 := by
  rcases lt_trichotomy (w.valuation L x) 1 with lt | eq | gt
  · exact False.elim ((ne_of_lt (h.small_of_adic_small x lt)) hx)
  · exact eq
  · have hi : w.valuation L x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ gt
    have hn := h.small_of_adic_small x⁻¹ hi
    simpa [map_inv₀, hx] using hn

/-- A square value in a completion gives even global order once an
element of the global field realizes the local square root's value. -/
theorem Centered.adic_value_square (h : Centered w v) (a t : Lˣ)
    (eqn : v (a:L) = v (t:L)^2) : w.valuation L (a:L) = w.valuation L (t:L)^2 := by
  have ht : v (t:L) ≠ 0 := (map_ne_zero v).mpr t.ne_zero
  have one : v ((a:L)/(t:L)^2) = 1 := by rw [map_div₀, map_pow, eqn, div_self (pow_ne_zero 2 ht)]
  have e := h.adic_unit_of_unit one
  rw [map_div₀, map_pow] at e
  exact (div_eq_one_iff_eq (pow_ne_zero 2 ((map_ne_zero _).mpr t.ne_zero))).mp e

section Conjugation
variable {A K N : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field N] [Algebra K N] [Algebra A N]
  [IsScalarTower A K N] [FiniteDimensional K N] [IsGalois K N]
local notation "O" => integralClosure A N

/-- The primes above a fixed prime of the affine line form one Galois
orbit. Conjugate the valuation rather than changing the local field. -/
theorem exists_conjugate_center (ν : HeightOneSpectrum A) (q : HeightOneSpectrum O)
    (under : q.asIdeal.under A = ν.asIdeal) (v : Valuation N Γ)
    (integral : ∀ a : A, v (algebraMap A N a) ≤ 1)
    (small : ∀ a : A, v (algebraMap A N a) < 1 ↔ a ∈ ν.asIdeal) :
    ∃ σ : Gal(N/K), Centered q (v.comap σ.toRingHom) := by
  let base : A →+* v.integer := (algebraMap A N).codRestrict _ integral
  let : Algebra A v.integer := base.toAlgebra
  let : IsScalarTower A v.integer N := IsScalarTower.of_algebraMap_eq' rfl
  have hi (z : O) : v (z:N) ≤ 1 := (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp z.property.tower_top
  let incl : O →+* v.integer := (algebraMap O N).codRestrict _ hi
  let ρ := (IsLocalRing.residue v.integer).comp incl
  let Q := RingHom.ker ρ
  have mem (z : O) : z ∈ Q ↔ v (z:N) < 1 := by
    change IsLocalRing.residue v.integer (incl z) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    rfl
  have contract : Q.under A = ν.asIdeal := Ideal.ext (fun a =>
    (mem (algebraMap A O a)).trans (small a))
  let : Q.IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨σ,hσ⟩ := Ideal.exists_comap_galRestrict_eq (R:=A) (K:=K) (L:=N) (S:=O)
    (p:=ν.asIdeal) (P₁:=Q) (P₂:=q.asIdeal) ⟨inferInstance,⟨contract.symm⟩⟩ ⟨inferInstance,⟨under.symm⟩⟩
  refine ⟨σ, ⟨fun z => ?_, fun z => ?_⟩⟩
  · change v (σ (algebraMap O N z)) ≤ 1
    rw [← algebraMap_galRestrict_apply A σ z]
    exact hi _
  · change v (σ (algebraMap O N z)) < 1 ↔ z ∈ q.asIdeal
    rw [← hσ, ← algebraMap_galRestrict_apply A σ z]
    exact (mem (galRestrict A K N O σ z)).symm

end Conjugation
end
end Fpt.MilneSelmer
