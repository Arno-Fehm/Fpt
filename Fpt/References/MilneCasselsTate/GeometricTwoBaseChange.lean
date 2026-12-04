import Fpt.References.MilneSelmer.GoodPlaces
import Fpt.References.MilneLocalEuler.EllipticFixed

/-! Geometric two-torsion under extension of a characteristic-three field.
-/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.MilneSelmer Fpt.MilneLocalEuler
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

private local instance closureTwo {F : Type} [Field F] [CharP F 3] : NeZero (2 : SeparableClosure F) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure F) 3 2).mp h; omega⟩

theorem geometricTwo_card {F : Type} [Field F] [CharP F 3] (W : WeierstrassCurve F)
    [W.IsElliptic] : Nat.card (GeometricTwo W) = 4 := by
  let : (W.toAffine.baseChange (SeparableClosure F)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap F (SeparableClosure F))).IsElliptic
  exact card_twoTorsion (W.toAffine.baseChange (SeparableClosure F))

/-- Every geometric two-torsion point after extending the base field comes
from one before extension. This uses all four points on both curves. -/
theorem fieldTwo_bijective_of_char_three {F L : Type} [Field F] [CharP F 3]
    [Field L] (W : WeierstrassCurve F) [W.IsElliptic] (j : F →+* L) :
    Function.Bijective (fieldTwo W j) := by
  let : CharP L 3 := charP_of_injective_ringHom j.injective 3
  have f := geometricTwo_card W
  have l := geometricTwo_card (W.map j)
  let : Finite (GeometricTwo W) := Nat.finite_of_card_ne_zero (f.trans_ne (by decide))
  let : Finite (GeometricTwo (W.map j)) := Nat.finite_of_card_ne_zero (l.trans_ne (by decide))
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨fieldTwo_injective W j,f.trans l.symm⟩

theorem local_principal_of_fieldTwo_zero {F L : Type} [Field F] [CharP F 3] [Field L]
    (W : WeierstrassCurve F) [W.IsElliptic] (j : F →+* L)
    (z : cocycles Gal(SeparableClosure F/F) (GeometricTwo W))
    (zero : (fieldLocalisation W j).hOneTwo (ellipticClass W z) = 0) :
    ∃ v : GeometricTwo W, ∀ h : Gal(SeparableClosure L/L),
      z.val (fieldRestriction j h) = fieldRestriction j h • v - v := by
  let T := GeometricTwo (W.map j)
  let G := Gal(SeparableClosure L/L)
  let localized := (localisation (fieldRestriction j) (fieldTwo W j) continuous_of_discreteTopology
    (fieldTwo_equivariant W j)).cocycles z
  have cmp : hOneTwoEquivContinuous G (Points (W.map j) (SeparableClosure L))
      ((fieldLocalisation W j).hOneTwo (ellipticClass W z)) =
      QuotientAddGroup.mk' (coboundary G T).range localized := by
    change QuotientAddGroup.mk' _ ((localisation (fieldRestriction j) (fieldTwo W j)
      continuous_of_discreteTopology (fieldTwo_equivariant W j)).cocycles
      ((torsionCocyclesEquiv _ _) ((torsionCocyclesEquiv _ _).symm z))) = _
    rw [AddEquiv.apply_symm_apply]
  rw [zero,map_zero] at cmp
  obtain ⟨w, hw⟩ := (QuotientAddGroup.eq_zero_iff localized).mp cmp.symm
  obtain ⟨v,rfl⟩ := (fieldTwo_bijective_of_char_three W j).surjective w
  refine ⟨v,fun h => fieldTwo_injective W j ?_⟩
  have e := congrArg (fun c : cocycles G T => c.val h) hw
  change h • fieldTwo W j v - fieldTwo W j v = fieldTwo W j (z.val (fieldRestriction j h)) at e
  rw [map_sub, fieldTwo_equivariant]
  exact e.symm

end
end Fpt.MilneCasselsTate
