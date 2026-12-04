import Fpt.References.MilneConstant.ShaCurvePointRestriction
import Fpt.References.MilneConstant.ShaArithmeticFieldPoints
import Fpt.References.MilneConstant.ConstantMapsQuotient
import Fpt.References.MilneConstant.ShaWeilConstantMapCharacter

/-! The geometric Kummer character of global elliptic maps from a curve
is additive and factors through maps modulo translation by constants. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicCurve WeierstrassCurve
open Fpt.CharThree Fpt.EllipticGalois FunctionField AddCommGroup
open CategoryTheory.MonObj
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] Classical.decEq
variable {k D κ F : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [IsAlgClosed κ]
    [Field F] [Algebra κ F] [Algebra κ (SeparableClosure F)] [IsScalarTower κ F (SeparableClosure F)]
local instance : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)
local notation "A" => GeometricPoints (constantModel D)
local notation "W" => constantModel κ
variable (M : CurveModel κ F)

def curveMapCharacter (fieldIso : (Δ) ≃+* F) :
    Additive (Over.mk M.toBase ⟶ Over.mk (W).projModelOver) →+
      ((Δ).fixingSubgroup → tateModule 2 A) :=
  (fieldPointCharacter (k:=k) (D:=D) (κ:=κ) fieldIso).comp (curveMapsEquivFieldPoints M W).toAddMonoidHom

theorem curveMapCharacter_constant (e : (Δ) ≃+* F)
    (P : Additive (Over.mk (𝟙 (Spec (.of κ))) ⟶ Over.mk (W).projModelOver)) :
    curveMapCharacter (k:=k) (D:=D) M e (ConstantMaps.constantMap (Over.mk M.toBase) (Over.mk (W).projModelOver) P) = 0 := by
  let a := ((W).projModelPointsMulEquiv P.toMul).toAdd
  let q := ConstantMaps.constantMap (Over.mk M.toBase) (Over.mk (W).projModelOver) P
  have eq : curveMapsEquivFieldPoints M W q = constantSchemePointMap (B:=F) W a := by
    apply (fieldPointSectionEquiv W).injective
    apply Subtype.ext
    change fieldPointSection W _ = fieldPointSection W _
    refine (curveMapsEquivFieldPoints_section M W q.toMul).trans <| Eq.trans ?_ (fieldPointSection_constantSchemePointMap W a).symm
    change arithmeticGenericSource M ≫ (Over.mkIdTerminal.from (Over.mk M.toBase)).left ≫ P.toMul.left = _
    rw [Over.mkIdTerminal_from_left]
    change arithmeticGenericSource M ≫ M.toBase ≫ P.toMul.left = _
    rw [← Category.assoc, arithmeticGenericSource_comp]
    exact congrArg (fun x => Spec.map (CommRingCat.ofHom (algebraMap κ F)) ≫ x) <|
      congrArg Over.Hom.left ((W).projModelPointsMulEquiv.symm_apply_apply P.toMul).symm
  change fieldPointCharacter e (curveMapsEquivFieldPoints M W q) = 0
  rw [eq]
  exact fieldPointCharacter_constantSchemePointMap e a

def curveMapCharacterModConstants (e : (Δ) ≃+* F) :
    (Additive (Over.mk M.toBase ⟶ Over.mk (W).projModelOver) ⧸
      (ConstantMaps.constantMap (Over.mk M.toBase) (Over.mk (W).projModelOver)).range) →+
      ((Δ).fixingSubgroup → tateModule 2 A) :=
  QuotientAddGroup.lift _ (curveMapCharacter (k:=k) (D:=D) M e) (by rintro _ ⟨p,rfl⟩; exact curveMapCharacter_constant (k:=k) (D:=D) M e p)

end
end Fpt.MilneConstant.ShaTate
