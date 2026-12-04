import Fpt.References.MilneConstant.TateThetaGeometricPoints
import Fpt.References.MilneConstant.TateTorsionTranslation

/-! Symmetry of an invertible module survives extension of the ground field. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (A : Over (Spec (.of k))) [GrpObj A]
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "p" => pullback.fst A.hom β

/-- Inversion on the geometric base change commutes with the projection. -/
theorem geometricBaseChange_inv_fst : ι[Aₖ].left ≫ p = p ≫ ι[A].left :=
  pullback.lift_fst _ _ _

/-- A symmetric line bundle pulls back to a symmetric line bundle on the
geometric base change. -/
theorem nonempty_iso_inv_geometricBaseChange (L : A.left.Modules)
    (hL : Nonempty (overPullback ι[A] L ≅ L)) :
    Nonempty (overPullback ι[Aₖ] ((Scheme.Modules.pullback p).obj L) ≅
      (Scheme.Modules.pullback p).obj L) := by
  obtain ⟨e⟩ := hL
  exact ⟨(pullbackComp ι[Aₖ].left p).app L ≪≫
    (pullbackCongr (geometricBaseChange_inv_fst A)).app L ≪≫
    ((pullbackComp p ι[A].left).app L).symm ≪≫ (Scheme.Modules.pullback p).mapIso e⟩

end
end Fpt.MilneConstant.TateGraph
