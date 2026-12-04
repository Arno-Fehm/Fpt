import Fpt.References.PoonenStoll.HalfTorsorScalarCup
import Fpt.References.PoonenStoll.HalfTorsorSignRestriction

/-! Restricting the scalar cocycle of a marked half gives the local Weil cup. -/

namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois Fpt.MilneTate Connecting
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

variable {K L : Type} [kField : Field K] [lField : Field L] [CharP K 3] [CharP L 3]
  (W : WeierstrassCurve K) [elliptic : W.IsElliptic] (ι : K →+* L)
local notation "Ks" => SeparableClosure K
local notation "Ls" => SeparableClosure L
local notation "G" => Gal(Ks/K)
local notation "H" => Gal(Ls/L)
local notation "A" => Points W Ks
local notation "B" => Points (W.map ι) Ls
local notation "WK" => (W.toAffine⁄Ks)
local notation "WL" => W.map ι
local notation "WT" => ((toAffine (W.map ι))⁄Ls)
local notation "FK" => WeierstrassCurve.Affine.FunctionField (W.toAffine⁄Ks)
local notation "FL" => WeierstrassCurve.Affine.FunctionField ((toAffine (W.map ι))⁄Ls)
local instance : (WK).IsElliptic := inferInstanceAs (W.map (algebraMap K Ks)).IsElliptic
local instance : (WL).IsElliptic := inferInstanceAs (W.map ι).IsElliptic
local instance : (WT).IsElliptic := inferInstanceAs ((W.map ι).map (algebraMap L Ls)).IsElliptic
local instance : IsAddKleinFour (torsionTwo (Points W (SeparableClosure K))) := geometricKlein W
local instance : IsAddKleinFour (torsionTwo (Points (W.map ι) (SeparableClosure L))) :=
  geometricKlein WL

/-- The cup of the local half with the restriction of the marked class is
the restriction of a single global scalar cocycle. -/
theorem ellipticBrauerCup_eq_restriction_of_scalar_differential
    (z : cocycles G A) (w : torsionTwo (cocycles G A))
    (f : @FunctionCochain K kField W elliptic z)
    (u : @ScalarTwoCocycle K kField)
    (hu : @IsScalarDifferential K kField W elliptic z f u)
    (ratio : ∀ (h : G) (S : torsionTwo A), translateFunction WK S.val (f h).toMul.val =
      algebraMap Ks (WK).toAffine.FunctionField
        ((muTwoSign Ks (weilTwo (torsionTwo A) S ((torsionCocyclesEquiv G A w).val h))).toMul : Ks) *
        (f h).toMul.val)
    {P Q : B}
    (fixed : Divisor.IsFixedPoint (show cocycles H B from (2 : ℕ) • (fieldLocalisation W ι).cocycles z) P)
    (hQ : (2 : ℕ) • Q = P) :
    ellipticBrauerCup WL
      (QuotientAddGroup.mk' _ (Divisor.localHalfCocycle ((fieldLocalisation W ι).cocycles z) fixed hQ))
      ((fieldLocalisation W ι).hOneTwo (QuotientAddGroup.mk' _ w)) =
        Brauer.restriction ι (QuotientAddGroup.mk' _ u) := by
  let _ := ι.toAlgebra
  let _ : Algebra K Ls := ((algebraMap L Ls).comp ι).toAlgebra
  let _ : IsScalarTower K L Ls := IsScalarTower.of_algebraMap_eq' rfl
  let j : Ks →ₐ[K] Ls := IsSepClosed.lift
  let _ := j.toAlgebra
  let ρ : Brauer.FunctionFieldAction K FK := torsorFunctionFieldAction W z
  let ell := fieldLocalisation W ι
  let zL := ell.cocycles z
  let η : Brauer.FunctionFieldAction L FL := torsorFunctionFieldAction WL zL
  let tr : Brauer.FunctionTransport j ρ η := twistedTransportAlong W ι z
  let r := Brauer.restrictAut j
  let fL := mapOneCochains r tr.onFunctions continuous_of_discreteTopology f
  let uL := mapTwoCocycles r (Brauer.mapScalars j) continuous_of_discreteTopology (Brauer.mapScalars_smul j) u
  have local_scalar (g h : H) : η.constants (uL.val (g,h)) = (differential fL).val (g,h) := by
    change η.constants (Brauer.mapScalars j (u.val (r g,r h))) = _
    rw [tr.onFunctions_constant, hu]
    exact congrArg (fun c : twoCocycles H η.Functions => c.val (g,h))
      (mapTwoCocycles_differential r tr.onFunctions continuous_of_discreteTopology
        tr.onFunctions_equivariant f)
  let wL : torsionTwo (cocycles H B) := ⟨ell.cocycles w.val, by
    change 2 • ell.cocycles w.val = 0
    rw [← map_nsmul, show 2 • w.val = 0 from w.property, map_zero]⟩
  have wL_value (h : H) :
      (torsionCocyclesEquiv H B wL).val h =
        extendTwo W (L := L) ((torsionCocyclesEquiv G A w).val (r h)) := rfl
  have local_ratio (h : H) (S : torsionTwo B) :
      translateFunction WT S.val (fL h).toMul.val =
        algebraMap Ls (WT).toAffine.FunctionField
          ((muTwoSign Ls (weilTwo (torsionTwo B) S ((torsionCocyclesEquiv H B wL).val h))).toMul : Ls) *
          (fL h).toMul.val := by
    rw [wL_value]
    exact extendFunction_translate_sign W (f (r h)).toMul.val
      ((torsionCocyclesEquiv G A w).val (r h)) (ratio (r h)) S
  have key := signToBrauer_twoCup_eq_scalar_differential WL zL fixed hQ fL uL local_scalar wL local_ratio
  change signToBrauer L (ellipticCup WL _ _) = _
  rw [ellipticCup, dif_pos (inferInstance : (WL).IsElliptic)]
  exact key

end
end Fpt.PoonenStoll.EllipticFunction
