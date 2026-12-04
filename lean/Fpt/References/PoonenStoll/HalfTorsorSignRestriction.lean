import Fpt.References.PoonenStoll.TwistedRestriction
import Fpt.References.MilneTate.CupLocalisation

/-! The deck-translation character of a rational function survives scalar
extension. All local geometric two-torsion points are obtained by extension. -/

namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois Fpt.MilneTate
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {K L : Type} [Field K] [Field L] [CharP K 3] [CharP L 3]
  [Algebra K L] [Algebra K (SeparableClosure L)] [IsScalarTower K L (SeparableClosure L)]
  [Algebra (SeparableClosure K) (SeparableClosure L)] [IsScalarTower K (SeparableClosure K) (SeparableClosure L)]
  (W : WeierstrassCurve K) [W.IsElliptic]
local notation "Ks" => SeparableClosure K
local notation "Ls" => SeparableClosure L
local notation "WL" => W.map (algebraMap K L)
local notation "WK" => (W.toAffine⁄Ks)
local notation "WT" => ((toAffine (W.map (algebraMap K L)))⁄Ls)
local notation "A" => Points W Ks
local notation "B" => Points WL Ls
local notation "ιs" => IsScalarTower.toAlgHom K Ks Ls
local instance : (WL).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic
local instance : (WK).IsElliptic := inferInstanceAs (W.map (algebraMap K Ks)).IsElliptic
local instance : (WT).IsElliptic := inferInstanceAs ((W.map (algebraMap K L)).map (algebraMap L Ls)).IsElliptic
local instance : IsAddKleinFour (torsionTwo (Points W (SeparableClosure K))) := geometricKlein W
local instance : IsAddKleinFour (torsionTwo (Points (W.map (algebraMap K L)) (SeparableClosure L))) :=
  geometricKlein WL

/-- Coordinate extension on geometric two-torsion. -/
def extendTwo : torsionTwo A →+ torsionTwo B :=
  ((extendPoints W L Ks Ls).comp (torsionTwo A).subtype).codRestrict _ (fun x => by
    change 2 • extendPoints W L Ks Ls x.val = 0
    rw [← map_nsmul, show 2 • x.val = 0 from x.property, map_zero])

theorem extendTwo_bijective : Function.Bijective (extendTwo W (L := L)) := by
  have inj : Function.Injective (extendPoints W L Ks Ls) := by
    let _ : IsScalarTower K K Ls := IsScalarTower.of_algebraMap_eq' (by ext; rfl)
    unfold extendPoints
    exact (AddEquiv.injective _).comp (Point.map_injective (W' := W.toAffine) ιs)
  let _ : Finite (torsionTwo B) := Nat.finite_of_card_ne_zero
    ((IsAddKleinFour.card_four (G := torsionTwo B)).trans_ne (by decide))
  apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)), by simp only [IsAddKleinFour.card_four]⟩

/-- A function with the prescribed deck-translation sign has that same
character after extending its coordinates to the local geometric curve. -/
theorem extendFunction_translate_sign (f : (WK).toAffine.FunctionField) (T : torsionTwo A)
    (ratio : ∀ S : torsionTwo A, translateFunction WK S.val f =
      algebraMap Ks (WK).toAffine.FunctionField ((muTwoSign Ks (weilTwo (torsionTwo A) S T)).toMul : Ks) * f)
    (S' : torsionTwo B) :
    translateFunction WT S'.val (extendFunction WK (ιs).toRingHom (geometricModel_map W ιs) f) =
      algebraMap Ls (WT).toAffine.FunctionField
        ((muTwoSign Ls (weilTwo (torsionTwo B) S' (extendTwo W (L := L) T))).toMul : Ls) *
          extendFunction WK (ιs).toRingHom (geometricModel_map W ιs) f := by
  obtain ⟨S, rfl⟩ := (extendTwo_bijective W (L := L)).surjective S'
  rw [weilTwo_injective _ (extendTwo_bijective W (L := L)).injective]
  change translateFunction WT (extendPoints W L Ks Ls S.val)
      (extendFunction WK (ιs).toRingHom (geometricModel_map W ιs) f) = _
  rw [← extendGeometricPoint_local W]
  refine (extendFunction_translate WK (ιs).toRingHom (geometricModel_map W ιs) S.val f).symm.trans ?_
  refine (congrArg (extendFunction WK (ιs).toRingHom (geometricModel_map W ιs)) (ratio S)).trans ?_
  rw [map_mul, extendFunction_constant]
  exact congrArg (fun c : Ls => algebraMap Ls (WT).toAffine.FunctionField c *
      extendFunction WK (ιs).toRingHom (geometricModel_map W ιs) f)
    (Fpt.MilneLocalEuler.signUnit_map (ιs).toRingHom
      (Multiplicative.ofAdd (weilTwo (torsionTwo A) S T)))

end
end Fpt.PoonenStoll.EllipticFunction
