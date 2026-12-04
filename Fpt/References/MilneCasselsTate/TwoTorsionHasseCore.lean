import Fpt.References.MilneCasselsTate.ElementwiseKummer
import Fpt.References.MilneCasselsTate.GeometricTwoBaseChange
import Fpt.References.MilneLocalEuler.EllipticFixed

/-! Hasse principle for H¹(k(T), E[2]) in characteristic three.
It is enough to test finite places. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.MilneSelmer Fpt.MilneLocalEuler
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

private local instance closureTwo {F : Type} [Field F] [CharP F 3] : NeZero (2 : SeparableClosure F) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure F) 3 2).mp h; omega⟩

variable {k : Type} [Field k] [CharP k 3] [Finite k]
variable (W : WeierstrassCurve (RatFunc k)) [W.IsElliptic] (detect : PermutationDetection k)
include detect

private theorem cocycle_zero_of_local (z : cocycles (GlobalGalois k) (GeometricTwo W))
    (loc : ∀ ν : FinitePlace k,
      (fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo (ellipticClass W z) = 0) :
    QuotientAddGroup.mk' (coboundary (GlobalGalois k) (GeometricTwo W)).range z = 0 := by
  let V := GeometricTwo W
  let : Finite V := Nat.finite_of_card_ne_zero ((geometricTwo_card W).trans_ne (by decide))
  let : Fintype (NonzeroPoints V) := Fintype.ofFinite _
  have localPrincipal (ν : FinitePlace k) := local_principal_of_fieldTwo_zero W
    (inclusion (some ν : Place k)) z (loc ν)
  exact class_zero_of_elementwise_principal (three_geometric_nonzero W) z
    (elementwise_principal_of_local detect z localPrincipal)

/-- A degree-one geometric two-torsion class over k(T) that vanishes at
every finite place already vanishes globally. -/
theorem twoTorsionHasse_of_detection (x : HOneTwo (geometricCoboundary W))
    (loc : ∀ ν : FinitePlace k,
      (fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo x = 0) : x = 0 := by
  let G := Gal(SeparableClosure (RatFunc k)/RatFunc k)
  let A := Points W (SeparableClosure (RatFunc k))
  let V := GeometricTwo W
  let e := hOneTwoEquivContinuous G A
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective (coboundary G V).range (e x)
  have hx : ellipticClass W z = x := e.injective ((classToContinuous W z).trans hz)
  have hc := cocycle_zero_of_local W detect z (fun ν =>
    (congrArg (fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo hx).trans (loc ν))
  exact e.injective (hz.symm.trans (hc.trans (map_zero e).symm))

/-- Equality in H¹ can likewise be tested at all finite places. -/
theorem twoTorsion_eq_of_finite_local_eq_of_detection (x y : HOneTwo (geometricCoboundary W))
    (he : ∀ ν : FinitePlace k, (fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo x =
      (fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo y) : x = y := by
  apply sub_eq_zero.mp
  apply twoTorsionHasse_of_detection W detect
  intro ν
  exact ((fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo.map_sub x y).trans (sub_eq_zero.mpr (he ν))

end
end Fpt.MilneCasselsTate
