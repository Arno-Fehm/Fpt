import Fpt.References.MilneConstant.ShaCurvePointGroup
import Fpt.References.MilneConstant.ShaArithmeticFieldPoints

/-! The geometric Kummer character of a constant scheme map is zero.
This follows from divisibility of the group of sections over the
algebraically closed constant field and functoriality of restriction. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonObj AlgebraicGeometry
open WeierstrassCurve Fpt.CharThree Fpt.EllipticGalois FunctionField
open scoped WeierstrassCurve.Affine CategoryTheory.MonObj
noncomputable section
attribute [local instance] Classical.decEq
variable {κ B : Type} [Field κ] [Field B] [Algebra κ B]

def constantSchemePointMap (W : WeierstrassCurve κ) [W.IsElliptic] :
    W.toAffine.Point →+ (W⁄B).toAffine.Point :=
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap κ B))) ⟶ 𝟙_ (Over (Spec (.of κ))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap κ B))) (by simp)
  let pull := ((yonedaMonObj (Over.mk W.projModelOver)).map g.op).hom.toAdditive
  (fieldPointSectionAddEquiv W).symm.toAddMonoidHom.comp
    (pull.comp W.projModelPointsMulEquiv.symm.toMonoidHom.toAdditive)

theorem fieldPointSection_constantSchemePointMap (W : WeierstrassCurve κ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    fieldPointSection W (constantSchemePointMap (B:=B) W P) =
      Spec.map (CommRingCat.ofHom (algebraMap κ B)) ≫ (W.projModelPointsEquiv.symm P).val := by
  exact congrArg (fun z => (Additive.toMul z).left)
    ((fieldPointSectionAddEquiv (F:=B) W).apply_symm_apply _)

variable {k D : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [CharP κ 3] [IsAlgClosed κ]
    [Algebra κ (SeparableClosure B)] [IsScalarTower κ B (SeparableClosure B)]
local instance : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero

theorem fieldPointCharacter_constantSchemePointMap
    (e : geometricConstantExtension k D (SeparableClosure D) ≃+* B)
    (P : (constantModel κ).toAffine.Point) :
    fieldPointCharacter e (constantSchemePointMap (B:=B) (constantModel κ) P) = 0 := by
  apply geometricPointCharacterHom_zero_of_divisible k
    ((arithmeticFieldPointHom e).comp (constantSchemePointMap (constantModel κ))) P
  intro n
  induction n with
  | zero => exact ⟨P,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    have halves : Function.Surjective (nsmulAddMonoidHom (α:=(constantModel κ).toAffine.Point) 2) :=
      double_surjective (1:κ) 0 one_ne_zero
    obtain ⟨b,hb⟩ := halves a
    exact ⟨b,by rw [pow_succ,mul_smul,show (2:ℤ) • b = a from hb,ha]⟩

end
end Fpt.MilneConstant.ShaTate
