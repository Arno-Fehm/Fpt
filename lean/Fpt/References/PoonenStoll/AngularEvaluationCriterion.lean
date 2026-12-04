import Fpt.References.PoonenStoll.AngularEvaluationGlobal
import Fpt.References.PoonenStoll.FiniteSupportPoint
import Fpt.References.PoonenStoll.FiniteSupportPlaceModel

/-! A common fixed point where all global chart polynomials take unit
values satisfies the angular-point condition in the Cassels–Tate criterion. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace EllipticFunction WeierstrassCurve
open scoped WeierstrassCurve.Affine Polynomial
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option quotPrecheck false

variable {k : Type} [Field k] [CharP k 3] [Finite k] {a b : RatFunc k} (ha : a ≠ 0)
variable (x : shaGroup a b) (family : Finset (globalFunctions a b ha x).Functions) (p : Place k)
local notation "K" => RatFunc k
local notation "L" => FieldAt p
local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L
local notation "W" => shortModel a b
local notation "WG" => ((W).toAffine⁄S)
local notation "V" => ((W).map (inclusion p))
local notation "zv" => (Divisor.localPointCocycle a b (representative a b x) p)
local notation "j" => (chartEmbedding (inclusion p))

theorem hasUnitAngularPoint_of_chart_values (A B C D : family → S[X])
    (presentation : ∀ f : family, f.val.toMul.val =
      algebraMap (WG).CoordinateRing (WG).FunctionField (affineChart WG (A f) (B f)) /
        algebraMap (WG).CoordinateRing (WG).FunctionField (affineChart WG (C f) (D f)))
    {r s : T} (h : (GeometricModel.geometricCurve p a b).toAffine.Nonsingular r s)
    (fixed : Divisor.IsFixedPoint zv (.some r s h))
    (hnum : ∀ f : family, IsGeometricUnit p (((A f).map j).eval r + s * ((B f).map j).eval r))
    (hden : ∀ f : family, IsGeometricUnit p (((C f).map j).eval r + s * ((D f).map j).eval r)) :
    HasUnitAngularPoint ha x family p := by
  let w := GeometricModel.geometricValue p
  have nz {c : T} (hc : IsGeometricUnit p c) : c ≠ 0 := by
    change w c = 1 at hc
    rintro rfl
    exact zero_ne_one ((map_zero w).symm.trans hc)
  letI : (W).IsElliptic := shortModel_elliptic ha
  refine ⟨.some r s h, fixed, ?_⟩
  intro f hf n _ d hd
  apply (isGeometricUnit_stage_iff p n d.val).mp
  rw [hd]
  let g : family := ⟨f, hf⟩
  have e := canonicalTransport_atTorsorPoint_chart ha x p f (A g) (B g) (C g) (D g)
    (presentation g) h (nz (hnum g)) (nz (hden g))
  rw [e]
  change w ((((A g).map j).eval r + s * ((B g).map j).eval r) /
    (((C g).map j).eval r + s * ((D g).map j).eval r)) = 1
  rw [map_div₀, show w (((A g).map j).eval r + s * ((B g).map j).eval r) = 1 from hnum g,
    show w (((C g).map j).eval r + s * ((D g).map j).eval r) = 1 from hden g, div_one]

end
end Fpt.PoonenStoll.HomogeneousSpace
