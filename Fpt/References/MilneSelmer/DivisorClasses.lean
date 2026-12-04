import Fpt.References.MilneSelmer.DivisorClassesIdeals
import Mathlib.GroupTheory.Index

/-! Finiteness of square classes unramified away from finitely many height-one
primes. Michael Stoll's `EllipticCurves/Mathlib/SelmerGroup.lean` proves
the general n-th-power theorem via S-integers. Here the empty-set fibers
are bounded by unit square classes, and Mathlib's parity map handles S. -/

namespace Fpt.MilneSelmer
open Fpt.MilneLocalEuler IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors
noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

local notation "H₀" => evenOutside K (∅ : Set (HeightOneSpectrum R))

private def unitClasses : modSquares Rˣ →* H₀ :=
  QuotientGroup.lift _ (selmerGroup.fromUnit (R := R) (K := K) (n := 2)) (by
    rintro _ ⟨a,rfl⟩
    change (selmerGroup.fromUnit (R := R) (K := K) (n := 2)) (a ^ 2) = 1
    apply Subtype.ext
    change QuotientGroup.mk ((Units.map (algebraMap R K : R →* K)) (a ^ 2)) = (1 : squareClasses K)
    rw [map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩)

private def representative (c : H₀) : Kˣ :=
  (QuotientGroup.mk'_surjective _ c.val).choose

private theorem representative_spec (c : H₀) :
    QuotientGroup.mk' _ (representative c) = c.val :=
  (QuotientGroup.mk'_surjective _ c.val).choose_spec

private theorem exists_half (c : H₀) :
    ∃ I : (FractionalIdeal R⁰ K)ˣ, I ^ 2 = toPrincipalIdeal R K (representative c) := by
  apply ideal_squareRoot
  have h : QuotientGroup.mk' _ (representative c) ∈ H₀ := (representative_spec c).symm ▸ c.property
  exact fun v => (mk_mem_evenOutside ∅ _).mp h v (Set.notMem_empty v)

private def halfIdeal (c : H₀) : (FractionalIdeal R⁰ K)ˣ := (exists_half c).choose
private def halfClass (c : H₀) : ClassGroup R := ClassGroup.mk K (halfIdeal c)

private theorem unit_in_fiber (c d : H₀) (hcd : halfClass c = halfClass d) :
    ∃ a : modSquares Rˣ, unitClasses a * d = c := by
  have h : ClassGroup.mk K (halfIdeal c / halfIdeal d) = 1 := by
    rw [map_div]; exact div_eq_one.mpr hcd
  obtain ⟨s,hs⟩ := exists_generator _ h
  let w := representative c / (representative d * s^2)
  have hw : toPrincipalIdeal R K w = 1 := by
    rw [show w = _ from rfl, map_div, map_mul, map_pow, hs,
      ← (exists_half c).choose_spec, ← (exists_half d).choose_spec]
    change halfIdeal c ^ 2 / (halfIdeal d ^ 2 * (halfIdeal c / halfIdeal d) ^ 2) = 1
    apply div_eq_one.mpr
    rw [div_pow, mul_comm, div_mul_cancel]
  obtain ⟨a,ha⟩ := principal_eq_one w hw
  refine ⟨QuotientGroup.mk a, Subtype.ext ?_⟩
  let q := QuotientGroup.mk' (powMonoidHom (α := Kˣ) 2).range
  change q ((Units.map (algebraMap R K : R →* K)) a) * d.val = c.val
  have hsq : q (s^2) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨s,rfl⟩
  rw [ha, show w = representative c / (representative d * s^2) from rfl, map_div, map_mul, hsq,
    mul_one (q (representative d))]
  change q (representative c) / q (representative d) * d.val = c.val
  rw [show q (representative c) = c.val from representative_spec c,
    show q (representative d) = d.val from representative_spec d, div_mul_cancel]

/-- Every everywhere-even square class is accounted for by a fiber over the
finite ideal class group and a square class of a unit of the ground ring. -/
theorem finite_everywhere_even [Finite (ClassGroup R)] [IsMulFG Rˣ] :
    Finite H₀ := by
  let : Finite (modSquares Rˣ) := Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_range_powMonoidHom_of_fg Rˣ (n := 2) (by decide))
  let D := Set.range (halfClass (R := R) (K := K))
  let base (i : D) : H₀ := i.property.choose
  let f (z : D × modSquares Rˣ) : H₀ := unitClasses z.2 * base z.1
  apply Finite.of_surjective f
  intro c
  let i : D := ⟨halfClass c, c, rfl⟩
  obtain ⟨a,ha⟩ := unit_in_fiber c (base i) i.property.choose_spec.symm
  exact ⟨(i,a),ha⟩

/-- Over a Dedekind domain with finite class group and finitely generated
units, the subgroup of square classes with even valuations outside finite
`S` is finite. -/
theorem finite_evenOutside [Finite (ClassGroup R)] [IsMulFG Rˣ]
    (S : Set (HeightOneSpectrum R)) (hS : S.Finite) : Finite (evenOutside K S) := by
  let : Finite S := hS
  let : Finite H₀ := finite_everywhere_even
  let f := selmerGroup.valuation (K := K) (S := S) (n := 2)
  apply f.finite_iff_finite_ker_range.mpr
  refine ⟨?_, inferInstance⟩
  change Finite (selmerGroup.valuation (K := K) (S := S) (n := 2)).ker
  rw [selmerGroup.valuation_ker_eq]
  exact Finite.of_injective _ (Subgroup.subgroupOfEquivOfLe (selmerGroup.monotone (Set.empty_subset S))).injective

/-- In a principal ideal domain every everywhere-even square class is a unit.
The valuation parities at S therefore bound the full group by the unit square
classes times two to the number of primes in S. -/
theorem card_evenOutside_of_pid_le [IsPrincipalIdealRing R] [Finite (modSquares Rˣ)]
    (S : Finset (HeightOneSpectrum R)) :
    Nat.card (evenOutside K (S : Set (HeightOneSpectrum R))) ≤ Nat.card (modSquares Rˣ) * 2 ^ S.card := by
  have sur : Function.Surjective (unitClasses (R := R) (K := K)) := by
    intro c
    have eq (z : H₀) : halfClass z = 1 :=
      ClassGroup.mk_eq_one_iff.mpr (halfIdeal z : FractionalIdeal R⁰ K).isPrincipal
    obtain ⟨u, hu⟩ := unit_in_fiber c (1 : H₀) ((eq c).trans (eq 1).symm)
    exact ⟨u, by simpa using hu⟩
  letI : Finite H₀ := Finite.of_surjective _ sur
  let f := selmerGroup.valuation (K := K) (S := (S : Set (HeightOneSpectrum R))) (n := 2)
  have kernel : Nat.card f.ker = Nat.card H₀ := by
    change Nat.card (selmerGroup.valuation (K := K) (S := (S : Set (HeightOneSpectrum R))) (n := 2)).ker = _
    rw [selmerGroup.valuation_ker_eq]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (selmerGroup.monotone (Set.empty_subset _))).toEquiv
  have image : Nat.card f.range ≤ 2 ^ S.card := by
    have h := Nat.card_le_card_of_injective (f := f.range.subtype) f.range.subtype_injective
    simpa [Nat.card_fun, Nat.card_eq_fintype_card] using h
  rw [← Subgroup.card_ker_mul_card_range f, kernel]
  exact Nat.mul_le_mul (Nat.card_le_card_of_surjective _ sur) image

end
end Fpt.MilneSelmer
