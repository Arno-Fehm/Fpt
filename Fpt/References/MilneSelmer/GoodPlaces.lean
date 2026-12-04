import Fpt.References.MilneGoodReduction.KummerRestriction
import Fpt.Section03.CharThree.ArithmeticCohomology
import Fpt.Section03.CharThree.LocalCubicCoordinates
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-! Outside a single finite set, inertia fixes the two-torsion coefficients
and every Selmer cocycle vanishes identically on inertia. These assertions
concern actual cocycles, so their restrictions to orbit stabilizers can be
tested on square roots by quadratic Kummer theory. -/
namespace Fpt.MilneSelmer
noncomputable section
open Fpt.CharThree Fpt.CompletedPlace Fpt.Kummer Fpt.EllipticGalois
open IsDedekindDomain Polynomial
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

variable {k : Type} [Field k]
local notation "F" => RatFunc k
local notation "G" => Gal(SeparableClosure F/F)

/-- The exceptional set contains the zeros and poles of the discriminant
coefficient and the poles of the constant coefficient. -/
def badPlaces (a b : F) : Set (FinitePlace k) :=
  HeightOneSpectrum.Support k[X] a ∪ HeightOneSpectrum.Support k[X] a⁻¹ ∪
    HeightOneSpectrum.Support k[X] b

theorem finite_badPlaces (a b : F) : (badPlaces a b).Finite :=
  ((HeightOneSpectrum.Support.finite _ _).union (HeightOneSpectrum.Support.finite _ _)).union
    (HeightOneSpectrum.Support.finite _ _)

variable [CharP k 3]

theorem good_off_badPlaces {a b : F} (ha : a ≠ 0) {ν : FinitePlace k}
    (good : ν ∉ badPlaces a b) :
    ((shortModel a b).map (inclusion (some ν : Place k))).HasGoodReduction
      (integers (FieldAt (some ν : Place k))) := by
  let P : Place k := some ν
  let K := FieldAt P
  let : CharP K 3 := charP_of_injective_ringHom (inclusion P).injective 3
  change ¬ ((1 < ν.valuation F a ∨ 1 < ν.valuation F a⁻¹) ∨ 1 < ν.valuation F b) at good
  push_neg at good
  have valPos : 0 < ν.valuation F a := (ν.valuation F).pos_iff.mpr ha
  have unit : ν.valuation F a = 1 := le_antisymm good.1.1 (by
    have h := good.1.2
    rw [map_inv₀] at h
    exact (inv_le_one₀ valPos).mp h)
  rw [shortModel_map]
  apply short_goodReduction (Valued.v : Valuation K Γ)
  · exact (value_inclusion P a).trans unit
  · exact (value_inclusion P b).le.trans good.2

section Localization
variable {K L : Type} [Field K] [Field L] (W : WeierstrassCurve K) (j : K →+* L)
local notation "GK" => Gal(SeparableClosure K/K)
local notation "GL" => Gal(SeparableClosure L/L)
local notation "A" => Points W (SeparableClosure K)
local notation "B" => Points (W.map j) (SeparableClosure L)

/-- A cocycle with two-torsion values represents a class in the project's
elliptic Kummer complex. -/
def ellipticClass (z : cocycles GK (torsionTwo A)) : HOneTwo (geometricCoboundary W) :=
  QuotientAddGroup.mk' _ ((torsionCocyclesEquiv GK A).symm z)

theorem classToContinuous (z : cocycles GK (torsionTwo A)) :
    hOneTwoEquivContinuous GK A (ellipticClass W z) = QuotientAddGroup.mk' _ z := by
  change QuotientAddGroup.mk' _ ((torsionCocyclesEquiv GK A) ((torsionCocyclesEquiv GK A).symm z)) = _
  rw [AddEquiv.apply_symm_apply]

private theorem localized_ellipticClass (z : cocycles GK (torsionTwo A)) :
    hOneTwoEquivContinuous GL B ((fieldLocalisation W j).hOneTwo (ellipticClass W z)) =
      QuotientAddGroup.mk' _ ((localisation (fieldRestriction j) (fieldTwo W j)
        continuous_of_discreteTopology (fieldTwo_equivariant W j)).cocycles z) := by
  change QuotientAddGroup.mk' _ ((localisation (fieldRestriction j) (fieldTwo W j)
    continuous_of_discreteTopology (fieldTwo_equivariant W j)).cocycles
    ((torsionCocyclesEquiv GK A) ((torsionCocyclesEquiv GK A).symm z))) = _
  rw [AddEquiv.apply_symm_apply]

theorem unramified_of_inertia_zero (z : cocycles GK (torsionTwo A)) (I : Subgroup GL)
    (zero : ∀ g : I, z.val (fieldRestriction j g.val) = 0) :
    TrivialOn I ((fieldLocalisation W j).hOneTwo (ellipticClass W z)) := by
  let l := (localisation (fieldRestriction j) (fieldTwo W j) continuous_of_discreteTopology
    (fieldTwo_equivariant W j)).cocycles z
  change restrictHOne I (hOneTwoEquivContinuous GL B _) = 0
  rw [localized_ellipticClass]
  have hr : restrictCocycle I l = 0 := by
    apply Subtype.ext
    funext g
    change fieldTwo W j (z.val (fieldRestriction j g.val)) = 0
    rw [zero g, map_zero]
  change QuotientAddGroup.mk' _ (restrictCocycle I l) = 0
  rw [hr, map_zero]

theorem vanishes_on_local_inertia (z : cocycles GK (torsionTwo A)) (I : Subgroup GL)
    (fixes : ∀ g : I, ∀ v : torsionTwo B, g.val • v = v)
    (unram : TrivialOn I ((fieldLocalisation W j).hOneTwo (ellipticClass W z))) :
    ∀ g : I, z.val (fieldRestriction j g.val) = 0 := by
  let localized := (localisation (fieldRestriction j) (fieldTwo W j) continuous_of_discreteTopology
    (fieldTwo_equivariant W j)).cocycles z
  change restrictHOne I (hOneTwoEquivContinuous GL B _) = 0 at unram
  rw [localized_ellipticClass] at unram
  obtain ⟨v,hv⟩ := (QuotientAddGroup.eq_zero_iff (restrictCocycle I localized)).mp unram
  intro g
  apply fieldTwo_injective W j
  have eqn := congrArg (fun c : cocycles I (torsionTwo B) => c.val g) hv
  change g.val • v - v = fieldTwo W j (z.val (fieldRestriction j g.val)) at eqn
  rw [fixes g v, sub_self] at eqn
  exact eqn.symm.trans (map_zero _).symm

end Localization

variable [Finite k]

theorem selmer_vanishes_off_badPlaces {a b : F} (ha : a ≠ 0)
    (z : cocycles G (torsionTwo (Points (shortModel a b) (SeparableClosure F))))
    (sel : ellipticClass (shortModel a b) z ∈ selmerGroup a b ha)
    (ν : FinitePlace k) (good : ν ∉ badPlaces a b) (g : absoluteInertia ν) :
    z.val (placeRestriction ν g.val) = 0 := by
  let P : Place k := some ν
  let W := shortModel a b
  let j := inclusion P
  let : (W.map j).HasGoodReduction (integers (FieldAt P)) := good_off_badPlaces ha good
  have h := (mem_selmerGroup_iff_locally_trivial a b ha _).mp sel P
  have ker : (fieldLocalisation W j).hOneTwo (ellipticClass W z) ∈ (forget (geometricCoboundary (W.map j))).ker :=
    ((fieldLocalisation W j).forget_commutes _).trans h
  exact vanishes_on_local_inertia W j z (absoluteInertia ν) (MilneGoodReduction.absoluteInertia_fixes_two ν _)
    (MilneGoodReduction.kummer_trivial_on_inertia ν _ _ ker) g

end
end Fpt.MilneSelmer
