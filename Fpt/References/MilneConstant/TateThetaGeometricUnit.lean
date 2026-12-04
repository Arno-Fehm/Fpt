import Fpt.References.MilneConstant.FiniteEtaleGroupMaps

/-! Identification of the geometric point over its own ground field. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

universe u
noncomputable section

/-- Over its own field, the geometric point object is the terminal object. -/
def geometricUnitIso (K : Type u) [Field K] :
    𝟙_ (Over (Spec (.of K))) ≅ GPoint (k := K) (K := K) := by
  apply eqToIso
  change Over.mk (𝟙 (Spec (.of K))) =
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K K)))
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

@[simp] theorem geometricUnitIso_hom_left (K : Type u) [Field K] :
    (geometricUnitIso K).hom.left = 𝟙 (Spec (.of K)) := by
  have h := (geometricUnitIso K).hom.w
  change (geometricUnitIso K).hom.left ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) =
    𝟙 (Spec (.of K)) at h
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] at h
  exact (Category.comp_id ((geometricUnitIso K).hom.left)).symm.trans h

end
end Fpt.MilneConstant.TateGraph
