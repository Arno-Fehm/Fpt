import Fpt.References.MilneConstant.QuotientTateComparison
import WeilConjectures.AlgebraicGeometry.AbelianVariety.GeometricPoints

/-! Geometric points of a group scheme as rational sections after base change. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "S" => 𝟙_ (Over (Spec (.of K)))

/-- The base change of a scheme over the ground field to the geometric field. -/
abbrev geometricConstantBaseChange (A : Over (Spec (.of k))) : Over (Spec (.of K)) :=
  (Over.pullback β).obj A

/-- Geometric points agree with sections of the group scheme after base change. -/
def geometricSections (A : Over (Spec (.of k))) [GrpObj A] :
    Gp (K := K) A ≃+ Additive (S ⟶ geometricConstantBaseChange (K := K) A) :=
  Scheme.pointsAddEquivBaseChangePoints A β

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
theorem geometricSections_left_fst (A : Over (Spec (.of k))) [GrpObj A]
    (x : Gp (K := K) A) :
    (geometricSections (K := K) A x).toMul.left ≫
      pullback.fst A.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) = x.toMul.left := by
  change (Scheme.pullbackDiagonalSection β ≫ (Over.pullback β).map x.toMul).left ≫
    pullback.fst A.hom β = x.toMul.left
  rw [Scheme.pullbackDiagonalSection_comp_map_left, pullback.lift_fst]

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
theorem geometricSections_natural {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    (f : A ⟶ B) [IsMonHom f] (x : Gp (K := K) A) :
    (geometricSections (K := K) B (onGeometricPoints (K := K) f x)).toMul =
      (geometricSections (K := K) A x).toMul ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map f := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have h : ((Over.pullback β).map f).left ≫ pullback.fst B.hom β =
        pullback.fst A.hom β ≫ f.left := pullback.lift_fst _ _ _
    rw [geometricSections_left_fst, Over.comp_left, Category.assoc, h,
      ← Category.assoc, geometricSections_left_fst]
    rfl
  · exact (Over.w _).trans (Over.w _).symm

end
end Fpt.MilneConstant.TateGraph
