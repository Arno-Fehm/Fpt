import Fpt.References.MilneConstant.FrobeniusScalarSubgroup

/-! The neutral component of the smooth reduced Frobenius kernel is an
actual abelian subvariety over the finite constant field. Its Frobenius is
the elliptic scalar as an equality of morphisms. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] [Finite k]
variable (J : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] (d : ℕ) (r : ℤ)
local notation "S" => scalarSubgroup J d r
local notation "i" => AlgebraicGeometry.GrpObj.identityComponentι (S)
local instance : IsProper (S).hom := (scalarSubgroup_smooth_proper J d r).2
local instance : Smooth (S).hom := (scalarSubgroup_smooth_proper J d r).1

abbrev scalarAbelianFactor := AlgebraicGeometry.GrpObj.identityComponent (S)

instance scalarAbelian_closed : IsClosedImmersion (i).left := by
  apply IsClosedImmersion.of_isPreimmersion
  exact (AlgebraicGeometry.GrpObj.range_identityComponentι (S)).symm ▸ isClosed_connectedComponent

instance scalarAbelian_isAbelian : IsAbelianVariety (scalarAbelianFactor J d r) := by
  have hp : IsProper (scalarAbelianFactor J d r).hom := by rw [←Over.w i]; infer_instance
  have hs : Smooth (scalarAbelianFactor J d r).hom := by rw [←Over.w i]; infer_instance
  exact {}

theorem scalarAbelian_frobenius :
    frobeniusEnd (scalarAbelianFactor J d r) d = (𝟙 (scalarAbelianFactor J d r))^r := by
  apply (cancel_mono i).mp
  rw [←frobeniusEnd_natural, scalarSubgroup_frobenius, GrpObj.comp_zpow, GrpObj.zpow_comp,
    Category.id_comp, Category.comp_id]

/-- The factor, with its finite-field embedding into the Jacobian. -/
def scalarAbelianInclusion : scalarAbelianFactor J d r ⟶ J :=
  i ≫ GrpObj.reducedι (GrpObj.ker (frobeniusDifferenceHom J d r)) ≫ GrpObj.kerι (frobeniusDifferenceHom J d r)

instance : IsMonHom (scalarAbelianInclusion J d r) := by unfold scalarAbelianInclusion; infer_instance

instance : IsClosedImmersion (scalarAbelianInclusion J d r).left := by
  unfold scalarAbelianInclusion
  simp only [Over.comp_left]
  infer_instance

end
end Fpt.MilneConstant.TateGraph
