import Fpt.References.MilneConstant.GeometricTateReduction
import WeilConjectures.AlgebraicGeometry.AbelianVariety.GeometricPoints

/-! Projection along a constant extension preserves geometric points and
intertwines restriction of automorphisms. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj
open AlgebraicGeometry AddCommGroup
noncomputable section
set_option quotPrecheck false
universe u

variable {k l K : Type u} [Field k] [Field l] [Field K]
    [Algebra k l] [Algebra l K] [Algebra k K] [IsScalarTower k l K]

local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap k l))
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap l K))
local notation "c" => Spec.map (CommRingCat.ofHom (algebraMap k K))

private theorem towerSpecMap : b ≫ a = c := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k l K]

variable (A : Over (Spec (.of k))) [GrpObj A]
local notation "Aₗ" => (Over.pullback a).obj A

private def towerSection :
    GPoint (k := l) (K := K) ⟶ (Over.pullback a).obj (GPoint (k := k) (K := K)) :=
  Over.homMk (pullback.lift (𝟙 _) b (by
    change (𝟙 (Spec (.of K))) ≫ c = b ≫ a
    rw [Category.id_comp, towerSpecMap])) (pullback.lift_snd _ _ _)

omit [GrpObj A] in
private theorem towerSection_comp_map_left (x : GPoint (k := k) (K := K) ⟶ A) :
    (towerSection (k := k) (l := l) (K := K) ≫ (Over.pullback a).map x).left =
      pullback.lift x.left b ((Over.w x).trans (towerSpecMap (k := k) (l := l) (K := K)).symm) := by
  apply pullback.hom_ext <;> simp [towerSection, Over.pullback_map_left]

/-- A geometric point over the enlarged ground field projects to the same
point over the original ground field. -/
def geometricPointsConstantExtension : Gp (K := K) A ≃+ Gp (K := K) Aₗ where
  toFun x := Additive.ofMul (towerSection ≫ (Over.pullback a).map x.toMul)
  invFun x := Additive.ofMul (Over.homMk (x.toMul.left ≫ pullback.fst A.hom a) (by
    change (x.toMul.left ≫ pullback.fst A.hom a) ≫ A.hom = c
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ a) (Over.w x.toMul) |>.trans towerSpecMap))
  left_inv x := by
    refine Additive.toMul.injective (Over.OverMorphism.ext ?_)
    change (towerSection ≫ (Over.pullback a).map x.toMul).left ≫ pullback.fst A.hom a = x.toMul.left
    rw [towerSection_comp_map_left, pullback.lift_fst]
  right_inv x := by
    refine Additive.toMul.injective (Over.OverMorphism.ext ?_)
    simp only [toMul_ofMul, towerSection_comp_map_left]
    apply pullback.hom_ext
    · simp
    · exact (pullback.lift_snd _ _ _).trans (Over.w x.toMul).symm
  map_add' x y := by
    refine congrArg Additive.ofMul ?_
    simp only [toMul_add, toMul_ofMul]
    rw [Functor.map_mul]
    exact MonObj.comp_mul _ _ _

theorem geometricPointsConstantExtension_left (x : Gp (K := K) Aₗ) :
    ((geometricPointsConstantExtension (l := l) A).symm x).toMul.left =
      x.toMul.left ≫ pullback.fst A.hom a := rfl

variable [IsAbelianVariety A]

/-- Arithmetic Galois action commutes with geometric point projection. -/
theorem geometricPointsConstantExtension_action (σ : K ≃ₐ[l] K) (x : Gp (K := K) Aₗ) :
    (geometricPointsConstantExtension (l := l) A).symm (pointAction Aₗ σ x) =
      pointAction A (σ.restrictScalars k) ((geometricPointsConstantExtension (l := l) A).symm x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [geometricPointsConstantExtension_left]
  change ((geometricBaseAut σ).left ≫ x.toMul.left) ≫ pullback.fst A.hom a =
    (geometricBaseAut (σ.restrictScalars k)).left ≫
      ((geometricPointsConstantExtension (l := l) A).symm x).toMul.left
  rw [geometricPointsConstantExtension_left, Category.assoc]
  rfl

end
end Fpt.MilneConstant.TateGraph
