import Fpt.References.PoonenStoll.FunctionTranslation
import Fpt.References.PoonenStoll.OriginSemilinear

/-! The two projections and the addition map of an elliptic curve have
pullbacks into the common field `K(E)(E)`. Translation in either factor
commutes with addition. These are the function maps for the product of
two torsors in the first-variable additivity calculation. -/

namespace Fpt.PoonenStoll.ProductPullback
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
local notation "F" => W.toAffine.FunctionField
local notation "WF" => (W.toAffine⁄F)

/-- The function field of the second elliptic curve over the function field of the first. -/
abbrev ProductField := (WF).FunctionField

def first : F →+* ProductField W := algebraMap F (ProductField W)
def second : F →+* ProductField W := extendFunction W (algebraMap K F) rfl

@[simp] theorem second_constant (c : K) : second W (algebraMap K F c) = first W (algebraMap K F c) :=
  extendFunction_constant W _ rfl c

variable [W.IsElliptic]
local instance : (WF).IsElliptic := inferInstanceAs (W.map (algebraMap K F)).IsElliptic

/-- Pullback along `(P,Q) ↦ P+Q`: translate the second factor by the
generic point of the first factor. -/
def addition : F →+* ProductField W :=
  (translateFunction WF (genericPoint W)).toRingHom.comp (second W)

/-- Translate the first variable, keeping the second variable fixed. -/
def moveFirst (P : W.toAffine.Point) : ProductField W ≃+* ProductField W :=
  coefficientEquiv (K := F) W (translateEquiv W P)

/-- Translate the second variable, keeping the first variable fixed. -/
def moveSecond (Q : W.toAffine.Point) : ProductField W ≃+* ProductField W :=
  (translateEquiv WF (extendGeometricPoint W (algebraMap K F) rfl Q)).toRingEquiv

theorem moveFirst_first (P : W.toAffine.Point) (f : F) :
    moveFirst W P (first W f) = first W (translateFunction W P f) :=
  coefficientEquiv_constant W (translateEquiv W P) f

theorem moveSecond_first (Q : W.toAffine.Point) (f : F) : moveSecond W Q (first W f) = first W f :=
  (translateFunction WF _).commutes f

theorem moveFirst_second (P : W.toAffine.Point) (f : F) : moveFirst W P (second W f) = second W f := by
  have eq : (moveFirst W P).toRingHom.comp (second W) = second W := by
    apply ringHom_ext W
    · intro c
      change moveFirst W P (second W _) = _
      rw [second_constant, moveFirst_first, AlgHom.commutes]
    · change moveFirst W P (extendFunction W _ rfl (xCoord W)) = _
      rw [extendFunction_x]
      exact (coefficientEquiv_x W _).trans (extendFunction_x W _ rfl).symm
    · change moveFirst W P (extendFunction W _ rfl (yCoord W)) = _
      rw [extendFunction_y]
      exact (coefficientEquiv_y W _).trans (extendFunction_y W _ rfl).symm
  exact DFunLike.congr_fun eq f

theorem moveSecond_second (Q : W.toAffine.Point) (f : F) :
    moveSecond W Q (second W f) = second W (translateFunction W Q f) := by
  exact (extendFunction_translate W (V := WF) (algebraMap K F) rfl Q f).symm

omit [W.IsElliptic] in
private theorem baseChange_eq_extend {L : Type*} [Field L] [Algebra K L] (P : W.toAffine.Point) :
    Point.baseChange (W' := W) K L P = extendGeometricPoint W (algebraMap K L) rfl P := by
  cases P <;> rfl

theorem moveFirst_addition (P : W.toAffine.Point) (f : F) :
    moveFirst W P (addition W f) = addition W (translateFunction W P f) := by
  let t := translateEquiv W P
  let g : Fpt.EllipticGalois.Points W F := genericPoint W
  let p : Fpt.EllipticGalois.Points W F := extendGeometricPoint W (algebraMap K F) rfl P
  have gen : t • g = g + p := (translateFunction_genericPoint W P).trans
    (congrArg (g + ·) (baseChange_eq_extend W (L := F) P))
  calc
    _ = translateFunction WF (t • g) (moveFirst W P (second W f)) := coefficient_translate W t g _
    _ = translateFunction WF (g + p) (second W f) := congrArg₂ (fun Q u => translateFunction WF Q u) gen (moveFirst_second W P f)
    _ = _ := (DFunLike.congr_fun (translateFunction_add WF g p) _).trans
      (congrArg (translateFunction WF g) (moveSecond_second W P f))

theorem moveSecond_addition (Q : W.toAffine.Point) (f : F) :
    moveSecond W Q (addition W f) = addition W (translateFunction W Q f) := by
  let q : Fpt.EllipticGalois.Points W F := extendGeometricPoint W (algebraMap K F) rfl Q
  let g : Fpt.EllipticGalois.Points W F := genericPoint W
  calc
    _ = translateFunction WF (q + g) (second W f) :=
      (DFunLike.congr_fun (translateFunction_add WF q g) (second W f)).symm
    _ = translateFunction WF (g + q) (second W f) :=
      congrArg (fun u : Fpt.EllipticGalois.Points W F => translateFunction WF u (second W f)) (add_comm q g)
    _ = _ := (DFunLike.congr_fun (translateFunction_add WF g q) (second W f)).trans
      (congrArg (translateFunction WF g) (moveSecond_second W Q f))

theorem move_both_addition (P Q : W.toAffine.Point) (f : F) :
    moveFirst W P (moveSecond W Q (addition W f)) = addition W (translateFunction W (P+Q) f) := by
  rw [moveSecond_addition, moveFirst_addition]
  exact congrArg (addition W) (DFunLike.congr_fun (translateFunction_add W P Q) f).symm

end
end Fpt.PoonenStoll.ProductPullback
