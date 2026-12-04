import Fpt.References.MilneConstant.ShaCurvePointGroup

/-! Composition with projection from the base-changed Weierstrass curve
respects the group operation on points valued in an arbitrary scheme. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeierstrassCurve
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open scoped CategoryTheory.MonObj
noncomputable section
universe u
variable {k F : Type u} [Field k] [Field F] [Algebra k F] (W : WeierstrassCurve k) [W.IsElliptic]

def projectiveMapsBaseChange {T : Scheme.{u}} (p : T ⟶ Spec (.of F)) :
    (Over.mk p ⟶ Over.mk (W.map (algebraMap k F)).projModelOver) →*
    (Over.mk (p ≫ Spec.map (CommRingCat.ofHom (algebraMap k F))) ⟶ Over.mk W.projModelOver) where
  toFun x := Over.homMk (x.left ≫ W.projModelBaseChange (algebraMap k F)) (by
    change (x.left ≫ W.projModelBaseChange (algebraMap k F)) ≫ W.projModelOver =
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap k F))
    rw [Category.assoc,projModelBaseChange_projModelOver,← Category.assoc]
    exact congrArg (fun m => m ≫ Spec.map (CommRingCat.ofHom (algebraMap k F))) x.w)
  map_one' := by
    ext1
    simp [Hom.one_def,Category.assoc]
  map_mul' x y := by
    ext1
    simp only [Hom.mul_def,Over.comp_left,Over.lift_left,mul_projModelOver_left,Category.assoc,
      additionMorphism_projModelBaseChange,Over.homMk_left]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp

end
end Fpt.MilneConstant.ShaTate
