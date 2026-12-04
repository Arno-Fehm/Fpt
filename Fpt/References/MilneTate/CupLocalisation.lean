import Fpt.References.MilneTate.CupElliptic
import Fpt.References.MilneTate.CupRestriction
import Fpt.Section03.General.PlaceRestriction

/-! The local two-Weil cup of the restrictions of two global classes is
the restriction of their global Brauer class. The Galois restriction
and coordinate extension are the ones used by the Selmer group. -/

namespace Fpt.MilneTate
open Fpt.EllipticGalois Fpt.Kummer Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
open Fpt.MilneLocalEuler Fpt.CompletedPlace
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {K L : Type} [Field K] [Field L]
local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L

private theorem injective_comp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : B ≃+ C) (f : A →+ B) (hf : Function.Injective f) : Function.Injective (e.toAddMonoidHom.comp f) :=
  e.injective.comp hf

theorem signToBrauer_restriction (ι : K →+* L) (c : hTwo Gal(S/K) MuTwo) :
    signToBrauer L (restrictMuTwo (fieldRestriction ι) c) = Brauer.restriction ι (signToBrauer K c) := by
  let := ι.toAlgebra
  let : Algebra K T := ((algebraMap L T).comp ι).toAlgebra
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let j : S →ₐ[K] T := IsSepClosed.lift
  let := j.toAlgebra
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective
    (differential : C(Gal(S/K),MuTwo) →+ twoCocycles Gal(S/K) MuTwo).range c
  simp only [signToBrauer, restrictMuTwo, Brauer.restriction, Brauer.restrictionWith, mapHTwo_mk]
  apply congrArg (QuotientAddGroup.mk' (differential :
    C(Gal(T/L), Brauer.Scalars L) →+ twoCocycles Gal(T/L) (Brauer.Scalars L)).range)
  apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  apply congrArg Additive.ofMul
  apply Units.ext
  exact (Fpt.MilneLocalEuler.signUnit_map j.toRingHom _).symm

variable [CharP K 3] [CharP L 3]

theorem ellipticCup_localisation (ι : K →+* L) (E : WeierstrassCurve K) [E.IsElliptic]
    (x y : HOneTwo (geometricCoboundary E)) :
    ellipticCup (E.map ι) ((fieldLocalisation E ι).hOneTwo x) ((fieldLocalisation E ι).hOneTwo y) =
      restrictMuTwo (fieldRestriction ι) (ellipticCup E x y) := by
  classical
  let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
  let : IsAddKleinFour (GeometricTwo (E.map ι)) := geometricKlein (E.map ι)
  let := ι.toAlgebra
  let : Algebra K T := ((algebraMap L T).comp ι).toAlgebra
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let j : S →ₐ[K] T := IsSepClosed.lift
  let := j.toAlgebra
  let : IsScalarTower K K T := IsScalarTower.of_algebraMap_eq' (by ext; rfl)
  let : IsAddKleinFour (torsionTwo (Points (E.baseChange L) T)) := geometricKlein (E.map ι)
  have inj : Function.Injective (extendPoints E L S T) := by
    unfold extendPoints
    apply injective_comp
    exact WeierstrassCurve.Affine.Point.map_injective (W':=E.toAffine) (IsScalarTower.toAlgHom K S T)
  simp only [ellipticCup, dif_pos (inferInstance : E.IsElliptic),
    dif_pos (inferInstance : (E.map ι).IsElliptic)]
  exact twoCup_restrict (restrictGalois K L S T) (extendPoints E L S T) inj (extendPoints_smul E L S T) x y

theorem ellipticBrauerCup_localisation (ι : K →+* L) (E : WeierstrassCurve K) [E.IsElliptic]
    (x y : HOneTwo (geometricCoboundary E)) :
    ellipticBrauerCup (E.map ι) ((fieldLocalisation E ι).hOneTwo x) ((fieldLocalisation E ι).hOneTwo y) =
      Brauer.restriction ι (ellipticBrauerCup E x y) := by
  change signToBrauer L (ellipticCup (E.map ι) ((fieldLocalisation E ι).hOneTwo x)
    ((fieldLocalisation E ι).hOneTwo y)) = Brauer.restriction ι (signToBrauer K (ellipticCup E x y))
  rw [ellipticCup_localisation, signToBrauer_restriction]

end
end Fpt.MilneTate
