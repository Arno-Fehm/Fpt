import Fpt.References.PoonenStoll.FunctionTranslation
import Fpt.References.PoonenStoll.OriginTwisted
import Fpt.Section03.General.EllipticLocalisation

/-! The canonical extension of elliptic rational functions intertwines the
global torsor cocycle and the localized torsor cocycle. In particular it
determines the restriction on the Brauer row without choosing a lift. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open Fpt.EllipticGalois Fpt.Kummer WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {K L : Type} [Field K] [Field L] (W : WeierstrassCurve K)

section Tower
variable [Algebra K L] [Algebra K (SeparableClosure L)] [IsScalarTower K L (SeparableClosure L)]
  [Algebra (SeparableClosure K) (SeparableClosure L)] [IsScalarTower K (SeparableClosure K) (SeparableClosure L)]

/-- Coordinate extension on the geometric curve equals the map on elliptic
points used by the local Selmer condition. -/
theorem extendGeometricPoint_local (P : Points W (SeparableClosure K)) :
    extendGeometricPoint (W.toAffine⁄(SeparableClosure K)) ((IsScalarTower.toAlgHom K (SeparableClosure K) (SeparableClosure L))).toRingHom (geometricModel_map W (IsScalarTower.toAlgHom K (SeparableClosure K) (SeparableClosure L))) P =
      extendPoints W L (SeparableClosure K) (SeparableClosure L) P := by
  cases P with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | some x y h =>
    obtain ⟨_,h₁⟩ := extendGeometricPoint_some (W.toAffine⁄(SeparableClosure K)) ((IsScalarTower.toAlgHom K (SeparableClosure K) (SeparableClosure L))).toRingHom (geometricModel_map W (IsScalarTower.toAlgHom K (SeparableClosure K) (SeparableClosure L))) h
    obtain ⟨_,h₂⟩ := extendPoints_some W L (SeparableClosure K) (SeparableClosure L) h
    exact h₁.trans h₂.symm

end Tower

variable [W.IsElliptic] (ι : K →+* L)
variable (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))

/-- Actual semilinear transport on the function fields of a torsor and its
restriction to a field extension. It uses exactly the separable-closure map
chosen by geometric point localization. -/
def twistedTransportAlong :
    Brauer.FunctionTransportAlong ι (torsorFunctionFieldAction W z)
      (torsorFunctionFieldAction (W.map ι) ((fieldLocalisation W ι).cocycles z)) := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  letI : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let i : (SeparableClosure K) →ₐ[K] (SeparableClosure L) := IsSepClosed.lift
  letI := i.toAlgebra
  let WK := W.toAffine⁄(SeparableClosure K)
  let WL := W.map ι
  let WT := WL.toAffine⁄(SeparableClosure L)
  letI : WK.IsElliptic := inferInstanceAs (W.map (algebraMap K (SeparableClosure K))).IsElliptic
  letI : WL.IsElliptic := inferInstanceAs (W.map ι).IsElliptic
  letI : WT.IsElliptic := inferInstanceAs ((W.map ι).map (algebraMap L (SeparableClosure L))).IsElliptic
  let z' := (localCochainMap W L (SeparableClosure K) (SeparableClosure L)).cocycles z
  change Brauer.FunctionTransport i (torsorFunctionFieldAction W z) (torsorFunctionFieldAction WL z')
  let m := untwistedTransport W i
  refine { fieldMap := m.fieldMap, on_constants := m.on_constants, equivariant := ?_ }
  intro σ f
  let g := Brauer.restrictAut i σ
  let P := -(z.val g)
  let e := geometricModel_map W i
  have hg : m.fieldMap (coefficientEquiv W g f) = coefficientEquiv WL σ (m.fieldMap f) :=
    m.equivariant σ f
  have hp : extendGeometricPoint WK i.toRingHom e P = -(z'.val σ) := by
    refine (extendGeometricPoint_local W (L := L) P).trans ?_
    exact (extendPoints W L (SeparableClosure K) (SeparableClosure L)).map_neg _
  change extendFunction WK i.toRingHom e (translateFunction WK P (coefficientEquiv W g f)) =
    translateFunction WT (-(z'.val σ)) (coefficientEquiv WL σ (m.fieldMap f))
  exact (extendFunction_translate WK i.toRingHom e P _).trans
    (congrArg₂ (fun Q x => translateFunction WT Q x) hp hg)

end
end Fpt.PoonenStoll.EllipticFunction
