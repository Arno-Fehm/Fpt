import Fpt.References.MilneSelmer.UnramifiedParityCharacters
import Mathlib.RingTheory.Valuation.Integers

/-! Unit square roots are inertia-fixed at every finite local field
inside the chosen separable closure of a characteristic-three completion. -/
namespace Fpt.MilneSelmer
open Fpt.CompletedPlace Fpt.LocalRamification Fpt.MilneGoodReduction Fpt.MilneLocalEuler IsLocalRing
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

theorem exists_nonsquare_unit {L Γ : Type*} [Field L] [CharP L 3]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ) [Finite (ResidueField w.integer)] :
    ∃ u : Lˣ, w (u:L) = 1 ∧ u ∉ (powMonoidHom 2 : Lˣ →* Lˣ).range := by
  have ho : (3 : w.integer) = 0 := Subtype.ext (CharP.cast_eq_zero L 3)
  have hr : (3 : ResidueField w.integer) = 0 := by simpa only [map_ofNat, map_zero] using congrArg (residue w.integer) ho
  have h₂ : ringChar (ResidueField w.integer) ≠ 2 := by
    rw [CharP.ringChar_of_prime_eq_zero (by decide : Nat.Prime 3) hr]
    decide
  obtain ⟨r,hr⟩ := FiniteField.exists_nonsquare h₂
  obtain ⟨a,ha⟩ := residue_surjective (R:=w.integer) r
  have hr₀ : r ≠ 0 := fun h => hr (h ▸ IsSquare.zero)
  have hu : IsUnit a := isUnit_of_map_unit (residue w.integer) a (isUnit_iff_ne_zero.mpr (ha ▸ hr₀))
  have hwa : w (a:L) = 1 := (Valuation.integer.integers w).one_of_isUnit hu
  have ha₀ : (a:L) ≠ 0 := fun h => zero_ne_one (by simpa only [h, map_zero] using hwa)
  refine ⟨Units.mk0 (a:L) ha₀,hwa,?_⟩
  rintro ⟨t,ht⟩
  have ht' : (t:L)^2 = (a:L) := congrArg Units.val ht
  have wt : w (t:L) = 1 := (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
    ((map_pow w (t:L) 2).symm.trans ((congrArg w ht').trans hwa))
  let t₀ : w.integer := ⟨(t:L),wt.le⟩
  have eqn : t₀ * t₀ = a := Subtype.ext (by simpa [t₀, pow_two] using ht')
  exact hr ⟨residue w.integer t₀, by rw [← ha, ← eqn, map_mul]⟩

variable {k : Type} [Field k] [CharP k 3] [Finite k] (ν : FinitePlace k)
local notation "K" => Completion ν
local notation "S" => SeparableClosure K

/-- The spectral valuation on any finite intermediate field, with no normality hypothesis. -/
def subfieldVal (E : IntermediateField K S) [FiniteDimensional K E] : Valuation E ℝ≥0 :=
  (finite_extension_spectral ν E).choose

instance (E : IntermediateField K S) [FiniteDimensional K E] :
    Finite (ResidueField (subfieldVal ν E).integer) := (finite_extension_spectral ν E).choose_spec.2.1

theorem subfieldVal_spectral (E : IntermediateField K S) [FiniteDimensional K E] (a : E) :
    (subfieldVal ν E a : ℝ) = placeSpectral (some ν : Place k) S (a:S) :=
  ((finite_extension_spectral ν E).choose_spec.2.2.2.2 a).trans (placeSpectral_map _ E.val a).symm

theorem inertia_fixes_unit_root (E : IntermediateField K S) [FiniteDimensional K E] (u : Eˣ)
    (hu : subfieldVal ν E (u:E) = 1) (t : S) (ht : t^2 = (u.val:S))
    (g : E.fixingSubgroup) (hg : g.val ∈ absoluteInertia ν) : g.val t = t := by
  obtain ⟨N,n,hn⟩ : ∃ (N : ResidueLevel ν) (n : N), N.toIntermediateField.val n = t :=
    ⟨FiniteGaloisIntermediateField.adjoin K ({t} : Set S),
      ⟨t,FiniteGaloisIntermediateField.subset_adjoin K _ (Set.mem_singleton t)⟩,rfl⟩
  have hsq : levelVal ν N (n^2) = 1 := by
    apply NNReal.eq
    calc
      (levelVal ν N (n^2) : ℝ) = placeSpectral (some ν : Place k) N (n^2) :=
        (finite_extension_spectral ν N).choose_spec.2.2.2.2 _
      _ = placeSpectral (some ν : Place k) S (N.toIntermediateField.val (n^2)) :=
        (placeSpectral_map (some ν : Place k) N.toIntermediateField.val (n^2)).symm
      _ = placeSpectral (some ν : Place k) S (t^2) := by rw [map_pow,hn]
      _ = (subfieldVal ν E (u:E) : ℝ) := by rw [ht]; exact (subfieldVal_spectral ν E (u:E)).symm
      _ = 1 := by rw [hu]; rfl
  have hw : levelVal ν N n = 1 := (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
    ((map_pow (levelVal ν N) n 2).symm.trans hsq)
  have fixed : g.val (u.val:S) = (u.val:S) :=
    (IntermediateField.mem_fixingSubgroup_iff E g.val).mp g.property (u.val:S) u.val.property
  have eqn : (g.val t)^2 = t^2 :=
    (map_pow g.val t 2).symm.trans ((congrArg g.val ht).trans (fixed.trans ht.symm))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eqn with yes | no
  · exact yes
  have hres := (trivial_residue_action_iff (levelVal ν N) (level_invariant ν N)
    (g.val.restrictNormal N)).mp (inertia_at_level ν N hg) ⟨n,hw.le⟩
  have he : g.val.restrictNormal N n = -n := Subtype.ext ((g.val.restrictNormal_commutes N n).trans
    ((congrArg g.val hn).trans (no.trans (congrArg Neg.neg hn.symm))))
  have : CharP K 3 := ((inclusion (some ν : Place k)).charP_iff_charP 3).mp inferInstance
  have : CharP N 3 := ((algebraMap K N).charP_iff_charP 3).mp inferInstance
  have same : g.val.restrictNormal N n - n = n := by
    rw [he]
    linear_combination -n * (CharP.cast_eq_zero N 3)
  exact False.elim ((not_lt_of_ge hw.ge) (show levelVal ν N n < 1 by simpa only [same] using hres))

end
end Fpt.MilneSelmer
