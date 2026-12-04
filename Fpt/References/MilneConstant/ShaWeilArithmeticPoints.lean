import Fpt.References.MilneConstant.ShaGeometricPointDescent
import Fpt.References.MilneConstant.ShaWeilTorsionBaseChange
import Fpt.Section03.General.ReductionBaseChange

/-! Comparison of arithmetic geometric points with the Weierstrass
equation over the full field of geometric constants. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree Fpt.EllipticGalois Fpt.EllipticReduction FunctionField
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

def pointsOverConstantsAction {K L B : Type} [Field K] [Field L] [Field B]
    [Algebra K L] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
    (W : WeierstrassCurve K) (σ : Gal(B/L)) : (W⁄B).toAffine.Point →+ (W⁄B).toAffine.Point :=
  Point.map (σ.restrictScalars K).toAlgHom

variable {k D κ F : Type} [Field k] [Field D] [Field F] [Field κ]
    [Algebra k (SeparableClosure D)] [Algebra κ F] [Algebra κ (SeparableClosure F)]
    [IsScalarTower κ F (SeparableClosure F)]
local notation "Ω" => SeparableClosure F
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)

private def modelEquiv {B : Type} [Field B] [DecidableEq B] {U V : WeierstrassCurve B}
    (h : U = V) : U.toAffine.Point ≃+ V.toAffine.Point := h ▸ AddEquiv.refl _

private theorem modelEquiv_some {B : Type} [Field B] [DecidableEq B] {U V : WeierstrassCurve B}
    (e : U = V) {x y : B} (h : U.toAffine.Nonsingular x y) :
    modelEquiv e (.some x y h) = .some x y (e ▸ h) := by cases e; rfl

def constantCurvePointEquiv (i : D →+* F) :
    GeometricPoints ((constantModel D).map i) ≃+ ((constantModel κ)⁄Ω).toAffine.Point := by
  have eq : ((constantModel D).map i).map (algebraMap F Ω) = (constantModel κ).map (algebraMap κ Ω) := by
    simp [constantModel, shortModel_map]
  exact modelEquiv eq

theorem constantCurvePointEquiv_galois (i : D →+* F) (σ : Galois F)
    (p : GeometricPoints ((constantModel D).map i)) :
    constantCurvePointEquiv (κ:=κ) i (σ • p) =
      pointsOverConstantsAction (constantModel κ) σ (constantCurvePointEquiv (κ:=κ) i p) := by
  cases p with
  | zero => change constantCurvePointEquiv (κ:=κ) i (σ • (0 : GeometricPoints _)) =
                pointsOverConstantsAction (constantModel κ) σ (constantCurvePointEquiv (κ:=κ) i 0)
            simp
  | some x y h =>
    change modelEquiv _ (.some (σ x) (σ y) _) =
      pointsOverConstantsAction (constantModel κ) σ (modelEquiv _ (.some x y h))
    erw [modelEquiv_some, modelEquiv_some]
    rfl

/-- The two separable closures give the same geometric points. The resulting
comparison intertwines the absolute group of the curve function field with
restriction to the geometric arithmetic subgroup. -/
def geometricPointsOverConstants (e : (Δ) ≃+* F) :
    GeometricPoints (constantModel D) ≃+ ((constantModel κ)⁄Ω).toAffine.Point :=
  (AddEquiv.ofBijective _ (geometricCurveMap_points_bijective e)).trans
    (constantCurvePointEquiv (κ:=κ) (e.toRingHom.comp (algebraMap D (Δ))))

theorem geometricPointsOverConstants_galois (e : (Δ) ≃+* F) (σ : Galois F)
    (a : GeometricPoints (constantModel D)) :
    geometricPointsOverConstants (κ:=κ) e ((geometricCurveMap e.toRingHom).res σ • a) =
      pointsOverConstantsAction (constantModel κ) σ (geometricPointsOverConstants (κ:=κ) e a) := by
  exact (congrArg (constantCurvePointEquiv (κ:=κ) _)
    ((geometricCurveMap e.toRingHom).equivariant σ a)).trans (constantCurvePointEquiv_galois _ σ _)

end
end Fpt.MilneConstant.ShaTate
