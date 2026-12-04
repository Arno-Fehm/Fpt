import Fpt.References.MilneConstant.ClosureEquiv
import Fpt.References.MilneConstant.LocalComposites
import Fpt.References.MilneConstant.LocalEmbeddingChoice
import Fpt.References.MilneConstant.LocalCohomologyEquiv

/-! The cohomology computed on the fixing subgroup agrees with the
absolute cohomology of the splitting field, compatibly with localization. -/
namespace Fpt.MilneConstant
open Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {K D : Type} [Field K] [Field D]
variable (L : FiniteGaloisIntermediateField K (SeparableClosure K)) (W : WeierstrassCurve K)

def absoluteHOneEquiv :
    continuousHOne L.fixingSubgroup (GeometricPoints W) ≃+ HOne (geometricCoboundary (W.map (algebraMap K L))) :=
  AddEquiv.ofBijective (squareLocalisation (groundProlongation L) W)
    (bijective_localisation (groundRestriction L W) (squareMap (groundProlongation L) W).points
      (squareMap (groundProlongation L) W).equivariant (groundRestriction_bijective L W)
      (groundProlongation_points_bijective L W))

variable (v : L →+* D)
private def compositeProlongation : SquareEmbedding L v where
  lift := (canonicalLocalMap (W.map (algebraMap K L)) v).lift.comp (groundProlongation L).lift
  agrees := fun x => (congrArg (canonicalLocalMap (W.map (algebraMap K L)) v).lift
    ((groundProlongation L).agrees x)).trans (canonicalLocalMap_base (W.map (algebraMap K L)) v x)

theorem absoluteHOneEquiv_localisation (j : SquareEmbedding L v)
    (x : continuousHOne L.fixingSubgroup (GeometricPoints W)) :
    (fieldLocalisation (W.map (algebraMap K L)) v).hOne (absoluteHOneEquiv L W x) = squareLocalisation j W x := by
  let j₀ := compositeProlongation L W v
  let f := squareMap (groundProlongation L) W
  let g := canonicalLocalMap (W.map (algebraMap K L)) v
  let h := squareMap j₀ W
  have hl (a : SeparableClosure K) : g.lift (f.lift a) = h.lift a :=
    (congrArg g.lift (squareMap_lift (groundProlongation L) W a)).trans (squareMap_lift j₀ W a).symm
  have comp := subgroup_localisation_comp L.fixingSubgroup f g h
    (squareMap_fixes (groundProlongation L) W) (squareMap_fixes j₀ W) hl x
  exact comp.trans (DFunLike.congr_fun (squareLocalisation_eq j₀ j W) x)

end
end Fpt.MilneConstant
