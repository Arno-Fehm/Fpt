import Fpt.References.MilneConstant.LocalMaps
import Fpt.References.MilneConstant.ModelChangePoints
import Fpt.References.MilneConstant.ModelChangeCohomology

/-! An isomorphism defined over a splitting field induces compatible
isomorphisms on the global and completed cohomology groups upstairs. -/
namespace Fpt.MilneConstant
open WeierstrassCurve Fpt.Kummer Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type} [Field F]
variable {L : FiniteGaloisIntermediateField F (SeparableClosure F)}
variable {W V : WeierstrassCurve F} [W.IsElliptic]
variable (C : VariableChange L) (hV : C • W.map (algebraMap F L) = V.map (algebraMap F L))

include hV in
private theorem globalModelChange :
    C.map L.val.toRingHom • geometricModel W = geometricModel V := by
  have eq := congrArg (fun E : WeierstrassCurve L => E.map L.val.toRingHom) hV
  rw [← map_variableChange,WeierstrassCurve.map_map,WeierstrassCurve.map_map] at eq
  exact eq

def globalPointsChange : GeometricPoints V ≃+ GeometricPoints W :=
  modelPoints (W:=geometricModel W) (V:=geometricModel V) _ (globalModelChange C hV)

theorem globalPointsChange_smul (s : L.fixingSubgroup) (P : GeometricPoints V) :
    globalPointsChange C hV (s • P) = s • globalPointsChange C hV P := by
  apply modelPoints_natural _ (galoisPoints_spec W s.val) (galoisPoints_spec V s.val)
  rw [VariableChange.map_map]
  apply congrArg C.map
  exact RingHom.ext fun x => s.property x

def upstairsHOneChange : continuousHOne L.fixingSubgroup (GeometricPoints V) ≃+
    continuousHOne L.fixingSubgroup (GeometricPoints W) :=
  coefficientEquiv (globalPointsChange C hV) (globalPointsChange_smul C hV)

end
end Fpt.MilneConstant
