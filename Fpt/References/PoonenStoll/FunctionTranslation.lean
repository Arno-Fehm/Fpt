import Fpt.References.PoonenStoll.FunctionBaseChange

/-! Pullback under translation commutes with extension of the geometric
coefficient field. This is the compatibility needed to localize a twisted
elliptic function field before choosing a local origin. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {K L : Type*} [Field K] [Field L] (W : WeierstrassCurve K)

/-- Extend the coordinates of a geometric point, identifying the models
by the same equality as for rational functions. -/
def extendGeometricPoint {V : WeierstrassCurve L} (j : K →+* L) (e : W.map j = V) :
    W.toAffine.Point →+ V.toAffine.Point := by
  letI := j.toAlgebra
  subst V
  exact Point.baseChange (W' := W) K L

theorem extendGeometricPoint_some {V : WeierstrassCurve L} (j : K →+* L) (e : W.map j = V)
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ h' : V.toAffine.Nonsingular (j x) (j y),
      extendGeometricPoint W j e (.some x y h) = .some (j x) (j y) h' := by
  let := j.toAlgebra
  subst V
  exact ⟨_, rfl⟩

section Algebra
variable [Algebra K L] [W.IsElliptic]
local notation "WL" => (W.map (algebraMap K L))
local notation "S" => WeierstrassCurve.Affine.FunctionField W.toAffine
local notation "T" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap K L))
local instance baseTarget : Algebra K T := ((algebraMap L T).comp (algebraMap K L)).toAlgebra
local instance : SMul K T := (baseTarget W (L := L)).toSMul
local instance : SMul L T := (inferInstance : Algebra L T).toSMul
local instance : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower K K T := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower K K S := IsScalarTower.of_algebraMap_eq' rfl

private def extendAlg : S →ₐ[K] T where
  __ := extendFunction W (algebraMap K L) rfl
  commutes' := extendFunction_constant W (algebraMap K L) rfl

private theorem extend_genericPoint :
    Point.map (W' := W) (extendAlg W (L := L)) (genericPoint W) = genericPoint WL :=
  (Point.some.injEq ..).mpr ⟨extendFunction_x W _ rfl, extendFunction_y W _ rfl⟩

omit [W.IsElliptic] in
private theorem extend_constantPoint (P : W.toAffine.Point) :
    Point.map (W' := W) (extendAlg W (L := L)) (Point.baseChange (W' := W) K S P) =
      Point.baseChange (W' := W) L T (Point.baseChange (W' := W) K L P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    exact (Point.some.injEq ..).mpr
      ⟨extendFunction_constant W (algebraMap K L) rfl x, extendFunction_constant W (algebraMap K L) rfl y⟩

set_option maxHeartbeats 1300000 in
private theorem extension_translate (P : W.toAffine.Point) (f : S) :
    extendFunction W (algebraMap K L) rfl (translateFunction W P f) =
      translateFunction WL (Point.baseChange (W' := W) K L P)
        (extendFunction W (algebraMap K L) rfl f) := by
  let m := Point.map (W' := W) (extendAlg W (L := L))
  let P' := Point.baseChange (W' := W) K L P
  let add : (W.toAffine⁄T).Point → (W.toAffine⁄T).Point → (W.toAffine⁄T).Point := (· + ·)
  have cmp (Q : (W.toAffine⁄L).Point) :
      (genericPoint WL + Point.baseChange (W' := WL) L T Q) =
        add (genericPoint WL) (Point.baseChange (W' := W) L T Q) := by
    cases Q <;> rfl
  have hpt : m (Point.map (W' := W) (translateFunction W P) (genericPoint W)) =
      Point.map (W' := WL) (translateFunction WL P') (genericPoint WL) := by
    refine (congrArg m (translateFunction_genericPoint W P)).trans ?_
    refine (m.map_add _ _).trans ?_
    refine (congrArg₂ add (extend_genericPoint W) (extend_constantPoint W P)).trans ?_
    exact (cmp P').symm.trans (translateFunction_genericPoint WL P').symm
  let a := extendAlg W (L := L)
  let b := (translateFunction WL P').restrictScalars K
  have h : a.comp (translateFunction W P) = b.comp a := by
    apply hom_ext_genericPoint W
    rw [← Point.map_map, ← Point.map_map]
    exact hpt.trans (congrArg (Point.map (W' := W) b) (extend_genericPoint W (L := L))).symm
  exact DFunLike.congr_fun h f

end Algebra

theorem extendFunction_translate [W.IsElliptic] {V : WeierstrassCurve L} [V.IsElliptic]
    (j : K →+* L) (e : W.map j = V) (P : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    extendFunction W j e (translateFunction W P f) =
      translateFunction V (extendGeometricPoint W j e P) (extendFunction W j e f) := by
  subst V
  let := j.toAlgebra
  exact extension_translate W P f

end
end Fpt.PoonenStoll.EllipticFunction
