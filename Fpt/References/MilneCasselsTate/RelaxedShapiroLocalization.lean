import Fpt.References.MilneCasselsTate.RelaxedInverseShapiro
import Fpt.References.MilneLocalEuler.PermutationSplittingHOne
import Fpt.References.MilneLocalEuler.EllipticFixed
import Fpt.References.MilneGoodReduction.LocalCondition
import Fpt.References.MilneSelmer.GoodPlaces
import Fpt.References.MilneTate.Definitions

/-! At good reduction the elliptic summand of the root-field unit class
is a local Kummer class, and the scalar summand is inertia-trivial. -/
namespace Fpt.MilneCasselsTate
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.MilneSelmer
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro MulAction
open Fpt.MilneDuality
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {k : Type} [Field k] [CharP k 3] [Finite k] {a b : RatFunc k}
local notation "F" => RatFunc k
local notation "S" => SeparableClosure F
local notation "G" => Gal(SeparableClosure (RatFunc k)/RatFunc k)
local notation "W" => shortModel a b
local notation "V" => GeometricTwo (shortModel a b)
local notation "X" => NonzeroPoints V

/-- Inertia at a place of good reduction fixes the nonzero global
two-torsion points under the chosen restriction map. -/
theorem good_place_fixes_nonzero_two (ha : a ≠ 0) (ν : FinitePlace k) (good : ν ∉ badPlaces a b)
    (g : absoluteInertia ν) (x : X) : placeRestriction ν g.val • x = x := by
  let p : Place k := some ν
  let : ((shortModel a b).map (inclusion p)).HasGoodReduction (integers (FieldAt p)) :=
    good_off_badPlaces ha good
  apply Subtype.ext
  apply fieldTwo_injective W (inclusion p)
  exact (fieldTwo_equivariant W (inclusion p) g.val x.val).trans
    (MilneGoodReduction.absoluteInertia_fixes_two ν _ g _)

variable [Fintype (NonzeroPoints (GeometricTwo (shortModel a b)))]

/-- Splitting an inertia-trivial permutation cocycle at good reduction
makes the scalar character inertia-trivial and the elliptic class Kummer. -/
theorem permutation_localization_of_inertia_zero (ha : a ≠ 0)
    (c : cocycles G (Functions X))
    (three : Nat.card X = 3)
    (ν : FinitePlace k) (good : ν ∉ badPlaces a b)
    (zero : ∀ g : absoluteInertia ν, c.val (placeRestriction ν g.val) = 0) :
    let C := permutationHOneEquiv G V three (QuotientAddGroup.mk' _ c)
    (∀ g : absoluteInertia ν, C.1.toMul (placeRestriction ν g.val) = 1) ∧
      localization a b (some ν)
        ((hOneTwoEquivContinuous G (Points W S)).symm C.2) ∈ localKummer a b (some ν) := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let p : Place k := some ν
  let : ((shortModel a b).map (inclusion p)).HasGoodReduction (integers (FieldAt p)) :=
    good_off_badPlaces ha good
  let e := permutationSplitting V three
  let s : cocycles G (Functions X) ≃+ Character G × cocycles G V :=
    splitCocyclesEquiv e (permutationSplitting_smul V three)
  let d := (s c).2
  constructor
  · intro g
    change (e (c.val (placeRestriction ν g.val))).1 = 0
    rw [zero g, map_zero]
    rfl
  · have hcont : (hOneTwoEquivContinuous G (Points W S)).symm
        ((permutationHOneEquiv G V three (QuotientAddGroup.mk' _ c)).2) = ellipticClass W d :=
      (hOneTwoEquivContinuous G (Points W S)).symm_apply_eq.mpr (classToContinuous W d).symm
    rw [hcont]
    change (fieldLocalisation W (inclusion p)).hOneTwo (ellipticClass W d) ∈
      (forget (geometricCoboundary ((shortModel a b).map (inclusion p)))).ker
    apply (MilneGoodReduction.kummer_iff_unramified ν _ _).mpr
    apply unramified_of_inertia_zero W (inclusion p) d
    intro g
    change (e (c.val (placeRestriction ν g.val))).2 = 0
    rw [zero g, map_zero]
    rfl

end
end Fpt.MilneCasselsTate
