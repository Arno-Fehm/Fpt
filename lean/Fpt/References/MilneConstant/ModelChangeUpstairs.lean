import Fpt.References.MilneConstant.LocalSquare
import Fpt.References.MilneConstant.ModelChangeGalois

/-! Compatibility of the global change of coordinates with localization. -/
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

variable {D : Type} [Field D] (v : L →+* D)

private abbrev localEmbedding : L →+* SeparableClosure D :=
  (algebraMap D (SeparableClosure D)).comp v

include hV in
private theorem localModelChange :
    C.map (localEmbedding v) • geometricModel ((W.map (algebraMap F L)).map v) =
      geometricModel ((V.map (algebraMap F L)).map v) := by
  unfold geometricModel
  rw [WeierstrassCurve.map_map (W:=W.map _),WeierstrassCurve.map_map (W:=V.map _)]
  exact (map_variableChange ..).trans (congrArg (fun E : WeierstrassCurve L => E.map (localEmbedding v)) hV)

def localPointsChange : GeometricPoints ((V.map (algebraMap F L)).map v) ≃+
    GeometricPoints ((W.map (algebraMap F L)).map v) :=
  modelPoints (W:=geometricModel ((W.map (algebraMap F L)).map v))
    (V:=geometricModel ((V.map (algebraMap F L)).map v)) _ (localModelChange C hV v)

theorem localPointsChange_smul (s : Galois D)
    (P : GeometricPoints ((V.map (algebraMap F L)).map v)) :
    localPointsChange C hV v (s • P) = s • localPointsChange C hV v P := by
  apply modelPoints_natural _ (galoisPoints_spec _ s) (galoisPoints_spec _ s)
  rw [VariableChange.map_map]
  exact congrArg C.map (RingHom.ext fun x => s.commutes _)

variable {v} (j : SquareEmbedding L v)

theorem localPointsChange_upstairs (P : GeometricPoints V) :
    localPointsChange C hV v ((squareMap j V).points P) =
      (squareMap j W).points (globalPointsChange C hV P) := by
  have coords (E : WeierstrassCurve F) : OnCoordinates (W:=geometricModel E)
      (V:=geometricModel ((E.map (algebraMap F L)).map v)) j.lift (squareMap j E).points := by
    rw [← show (squareMap j E).lift = j.lift from RingHom.ext (squareMap_lift j E)]
    exact (squareMap j E).coordinates
  apply modelPoints_natural _ (coords W) (coords V)
  rw [VariableChange.map_map]
  exact congrArg C.map (RingHom.ext j.agrees)

theorem upstairsHOneChange_localisation
    (x : continuousHOne L.fixingSubgroup (GeometricPoints V)) :
    coefficientEquiv (localPointsChange C hV v) (localPointsChange_smul C hV v)
      (squareLocalisation j V x) = squareLocalisation j W (upstairsHOneChange C hV x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  apply congrArg (QuotientAddGroup.mk' (geometricCoboundary ((W.map (algebraMap F L)).map v)).range)
  apply Subtype.ext
  funext s
  let r (E : WeierstrassCurve F) : L.fixingSubgroup := ⟨(squareMap j E).res s,squareMap_fixes j E s⟩
  change localPointsChange C hV v ((squareMap j V).points (z.val (r V))) =
    (squareMap j W).points (globalPointsChange C hV (z.val (r W)))
  rw [localPointsChange_upstairs,show r V = r W from Subtype.ext (DFunLike.congr_fun (squareMap_res_eq j V W) s)]

theorem upstairsHOneChange_local_zero_iff (x : continuousHOne L.fixingSubgroup (GeometricPoints V)) :
    squareLocalisation j V x = 0 ↔ squareLocalisation j W (upstairsHOneChange C hV x) = 0 := by
  let e := coefficientEquiv (localPointsChange C hV v) (localPointsChange_smul C hV v)
  have eq := upstairsHOneChange_localisation C hV j x
  constructor
  · intro h
    exact eq.symm.trans ((congrArg e h).trans e.map_zero)
  · intro h
    exact e.injective (eq.trans (h.trans e.map_zero.symm))

end
end Fpt.MilneConstant
