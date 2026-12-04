import Fpt.References.MilneConstant.FrobeniusEigenkernelTate

/-! The reduced Frobenius kernel is a smooth proper closed subgroup of the
Jacobian on which the Frobenius endomorphism itself is multiplication
by r. Passing to the reduction preserves all geometric points. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] [Finite k]
variable (J : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] (d : ℕ) (r : ℤ)
local notation "H" => GrpObj.ker (frobeniusDifferenceHom J d r)
local notation "i" => GrpObj.kerι (frobeniusDifferenceHom J d r)

instance eigenkernel_closed : IsClosedImmersion (i).left := by
  let sq := (GrpObj.isPullback_kerι (frobeniusDifferenceHom J d r)).map (Over.forget _)
  exact MorphismProperty.of_isPullback sq.flip (inferInstance : IsClosedImmersion η[J].left)

instance eigenkernel_proper : IsProper (H).hom := by
  rw [←Over.w i]
  infer_instance

abbrev scalarSubgroup := GrpObj.reduced H

/-- The Frobenius equality on the subgroup is an equality of ground-field
morphisms and therefore persists under scalar extension. -/
theorem eigenkernel_frobenius :
    frobeniusEnd H d = (𝟙 H)^r := by
  apply (cancel_mono i).mp
  rw [←frobeniusEnd_natural, GrpObj.zpow_comp, Category.id_comp]
  have h : i ≫ (frobeniusEnd J d / (𝟙 J)^r) = 1 := GrpObj.kerι_comp (frobeniusDifferenceHom J d r)
  rw [GrpObj.comp_div,GrpObj.comp_zpow,Category.comp_id] at h
  exact div_eq_one.mp h

/-- The reduced subgroup has exactly the same scalar Frobenius. -/
theorem scalarSubgroup_frobenius :
    frobeniusEnd (scalarSubgroup J d r) d = (𝟙 (scalarSubgroup J d r))^r := by
  apply (cancel_mono (GrpObj.reducedι H)).mp
  rw [←frobeniusEnd_natural, eigenkernel_frobenius, GrpObj.comp_zpow, GrpObj.zpow_comp,
    Category.id_comp, Category.comp_id]

theorem scalarSubgroup_smooth_proper :
    Smooth (scalarSubgroup J d r).hom ∧ IsProper (scalarSubgroup J d r).hom := by
  refine ⟨inferInstance,?_⟩
  rw [←Over.w (GrpObj.reducedι H)]
  infer_instance

variable {K : Type u} [Field K] [Algebra k K]

/-- Passing to the smooth reduced kernel does not change any field-valued point. -/
def scalarSubgroupPointsEquiv :
    (GPoint (k:=k) (K:=K) ⟶ scalarSubgroup J d r) ≃ eigenkernelPoints (K:=K) J d r := by
  haveI : IsReduced (GPoint (k:=k) (K:=K)).left := inferInstanceAs (IsReduced (Spec (.of K)))
  let e : (GPoint (k:=k) (K:=K) ⟶ scalarSubgroup J d r) ≃ (GPoint (k:=k) (K:=K) ⟶ H) :=
    { toFun := fun x => x ≫ GrpObj.reducedι H
      invFun := GrpObj.reducedLift H
      left_inv := fun x => (cancel_mono (GrpObj.reducedι H)).mp (GrpObj.reducedLift_reducedι H _)
      right_inv := fun x => GrpObj.reducedLift_reducedι H x }
  exact e.trans (eigenkernelPointsEquiv J d r)

theorem finite_scalarSubgroup_tate_zero
    (finite : Finite (GPoint (k:=k) (K:=K) ⟶ scalarSubgroup J d r)) :
    Subsingleton (AddCommGroup.tateModule 2 (eigenkernelPoints (K:=K) J d r)) := by
  letI : Finite (eigenkernelPoints (K:=K) J d r) :=
    Finite.of_equiv _ (scalarSubgroupPointsEquiv (K:=K) J d r)
  exact Fpt.MilneConstant.subsingleton_tate_of_finite_primary

end
end Fpt.MilneConstant.TateGraph
