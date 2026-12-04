import Fpt.References.MilneConstant.FrobeniusAbelianFactor

/-! The additive identification of points of the smooth reduced Frobenius
subgroup with the eigenpoints of the original Jacobian. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
universe u
noncomputable section
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
variable (J : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] (d : ℕ) (r : ℤ)
local notation "S" => scalarSubgroup J d r
local notation "H" => GrpObj.ker (frobeniusDifferenceHom J d r)

/-- The closed embedding of the smooth reduced subgroup into the original Jacobian. -/
def scalarSubgroupInclusion : S ⟶ J :=
  GrpObj.reducedι (H) ≫ GrpObj.kerι (frobeniusDifferenceHom J d r)

instance : Mono (scalarSubgroupInclusion J d r) := by unfold scalarSubgroupInclusion; infer_instance

instance : IsMonHom (scalarSubgroupInclusion J d r) := by unfold scalarSubgroupInclusion; infer_instance

instance scalarSubgroup_comm : IsCommMonObj (S) where
  mul_comm := by
    let j := scalarSubgroupInclusion J d r
    apply (cancel_mono j).mp
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, ← BraidedCategory.braiding_naturality,
      Category.assoc, IsCommMonObj.mul_comm]

def scalarSubgroupPointsAddEquiv :
    Gp (K:=K) (S) ≃+ eigenkernelPoints (K:=K) J d r where
  __ := (Additive.toMul : Gp (K:=K) (S) ≃ _).trans (scalarSubgroupPointsEquiv (K:=K) J d r)
  map_add' x y := by
    apply Subtype.ext
    apply Additive.toMul.injective
    change ((x.toMul * y.toMul) ≫ GrpObj.reducedι (H)) ≫ GrpObj.kerι _ =
      ((x.toMul ≫ GrpObj.reducedι (H)) ≫ GrpObj.kerι _) * ((y.toMul ≫ GrpObj.reducedι (H)) ≫ GrpObj.kerι _)
    rw [MonObj.mul_comp,MonObj.mul_comp]

end
end Fpt.MilneConstant.TateGraph
