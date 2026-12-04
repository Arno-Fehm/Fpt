import Nyll.SchemeTheory.FunctionFields.Functoriality
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Generic-point identifications for regular functions on projection charts. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- Taking function-field germs commutes with restriction between nonempty opens. -/
theorem germToFunctionField_restrict (U V : Y.Opens) [Nonempty U] [Nonempty V]
    (i : U ⟶ V) :
    Y.presheaf.map i.op ≫ Y.germToFunctionField U = Y.germToFunctionField V :=
  Y.presheaf.germ_res i _ _

private theorem eqToHom_stalk_eq_stalkCongr (Y : Scheme.{u}) {y z : Y} (e : y = z) :
    eqToHom (congrArg (fun w ↦ Y.presheaf.stalk w) e) =
      (Y.presheaf.stalkCongr (.of_eq e)).hom := by
  subst z
  exact (Y.presheaf.stalkSpecializes_refl _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The rational pullback is compatible with pullback of a regular function on a nonempty open. -/
theorem functionFieldMap_comp_germToFunctionField
    (q : X ⟶ Y) (hq : DenseRange q) (U : Y.Opens) [Nonempty U]
    [Nonempty (q ⁻¹ᵁ U)] :
    (Scheme.Hom.functionFieldMap q hq).comp (Y.germToFunctionField U).hom =
      (X.germToFunctionField (q ⁻¹ᵁ U)).hom.comp (q.app U).hom := by
  let e : genericPoint Y = q (genericPoint X) :=
    (q.map_genericPoint_of_denseRange hq).symm
  have he := eqToHom_stalk_eq_stalkCongr Y e
  unfold Scheme.Hom.functionFieldMap
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  apply congrArg CommRingCat.Hom.hom
  rw [show eqToHom _ = (Y.presheaf.stalkCongr (.of_eq e)).hom from he]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  rw [← Category.assoc]
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  exact q.germ_stalkMap U (genericPoint X) _

/-- On every nonempty chart, regular functions on the source of a finite map
are integral over the target chart, also after taking rational germs. -/
theorem isIntegral_germ_of_finite_app
    (q : X ⟶ Y) [IsFinite q] (hq : DenseRange q)
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U] [Nonempty (q ⁻¹ᵁ U)]
    (x : Γ(X, q ⁻¹ᵁ U)) :
    letI : Algebra Y.functionField X.functionField :=
      (Scheme.Hom.functionFieldMap q hq).toAlgebra
    letI : Algebra Γ(Y, U) X.functionField :=
      ((Scheme.Hom.functionFieldMap q hq).comp (Y.germToFunctionField U).hom).toAlgebra
    IsIntegral Γ(Y, U) (X.germToFunctionField (q ⁻¹ᵁ U) x) := by
  let : Algebra Γ(Y, U) X.functionField :=
    ((Scheme.Hom.functionFieldMap q hq).comp (Y.germToFunctionField U).hom).toAlgebra
  let : Algebra Γ(Y, U) Γ(X, q ⁻¹ᵁ U) := (q.app U).hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, q ⁻¹ᵁ U) := q.finite_app U hU
  have : IsScalarTower Γ(Y, U) Γ(X, q ⁻¹ᵁ U) X.functionField :=
    IsScalarTower.of_algebraMap_eq' (functionFieldMap_comp_germToFunctionField q hq U)
  exact (Algebra.IsIntegral.isIntegral (R := Γ(Y, U)) x).algebraMap

/-- A dominant locally quasi-finite morphism induces a finite function-field extension. -/
theorem finite_functionFieldMap_of_locallyQuasiFinite
    (q : X ⟶ Y) [LocallyQuasiFinite q] (hq : DenseRange q) :
    letI : Algebra Y.functionField X.functionField :=
      (Scheme.Hom.functionFieldMap q hq).toAlgebra
    FiniteDimensional Y.functionField X.functionField := by
  let e : Y.presheaf.stalk (genericPoint Y) ≅
      Y.presheaf.stalk (q (genericPoint X)) :=
    eqToIso (congrArg (fun y ↦ Y.presheaf.stalk y)
      (q.map_genericPoint_of_denseRange hq).symm)
  have he : e.hom.hom.Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso e.hom).2
  have hqf : (Scheme.Hom.functionFieldMap q hq).QuasiFinite :=
    (q.quasiFiniteAt (genericPoint X)).comp (.of_finite he)
  let : Algebra Y.functionField X.functionField :=
    (Scheme.Hom.functionFieldMap q hq).toAlgebra
  have : Algebra.QuasiFinite Y.functionField X.functionField := hqf.toAlgebra
  exact Module.Finite.of_quasiFinite

end

end Fpt.MilneConstant
