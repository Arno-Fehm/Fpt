import Fpt.References.PoonenStoll.ShortTorsorCoordinates
import Fpt.References.PoonenStoll.EllipticTorsors

/-! Canonical torsor coordinates after base change of a short Weierstrass
equation. The function field action is the one used by the local Brauer row. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace EllipticFunction
noncomputable section
attribute [local instance] Classical.decEq

private def coordinatesOfShortModelEq {K : Type} [Field K] [CharP K 3]
    (W : WeierstrassCurve K) [W.IsElliptic] (a b : K) (ha : a ≠ 0) (hW : W = shortModel a b)
    (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))) : TorsorCoordinates W z where
  functions := torsorFunctionFieldAction W z
  on_principal := by
    subst W
    exact (shortTorsorCoordinates a b ha z).on_principal

variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0)

def completedTorsorCoordinates (x : shaGroup a b) (v : Place k) :
    TorsorCoordinates ((shortModel a b).map (inclusion v))
      (Divisor.localPointCocycle a b (representative a b x) v) where
  functions := completedFunctions a b ha x v
  on_principal := by
    letI : CharP (FieldAt v) 3 := ((inclusion v).charP_iff_charP 3).mp inferInstance
    letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
    exact (coordinatesOfShortModelEq ((shortModel a b).map (inclusion v))
      (inclusion v a) (inclusion v b) ((map_ne_zero (inclusion v)).mpr ha)
      (shortModel_map (inclusion v) a b) (Divisor.localPointCocycle a b (representative a b x) v)).on_principal

theorem completedTorsorCoordinates_functions (x : shaGroup a b) (v : Place k) :
    (completedTorsorCoordinates ha x v).functions = completedFunctions a b ha x v := rfl

end
end Fpt.PoonenStoll.HomogeneousSpace
