import Fpt.References.MilneConstant.ShaGeometricRestriction

/-! When the model identifies its function field with the geometric
constant compositum, its absolute Galois group detects every geometric
monodromy value. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree FunctionField
noncomputable section
variable {k D F : Type} [Field k] [Field D] [Field F] [Algebra k (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S

theorem geometricCurveMap_res_image (e : (Δ) ≃+* F) :
    (geometricCurveMap e.toRingHom).res.toMonoidHom.range = (Δ).fixingSubgroup := by
  let g := geometricCurveMap e.toRingHom
  apply le_antisymm
  · rintro _ ⟨σ,rfl⟩
    exact geometricCurveMap_res_mem e.toRingHom σ
  · intro h hh
    letI : Algebra F S := ((algebraMap (Δ) S).comp e.symm.toRingHom).toAlgebra
    have fix (x : F) : h (algebraMap F S x) = algebraMap F S x :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh _ (e.symm x).property
    have base (x : F) : g.lift (algebraMap F S x) = algebraMap F (SeparableClosure F) x :=
      (geometricCurveMap_lift e.toRingHom (e.symm x)).trans (congrArg _ (e.apply_symm_apply x))
    let a : S →ₐ[F] SeparableClosure F := ⟨g.lift, base⟩
    let b : S →ₐ[F] SeparableClosure F := ⟨g.lift.comp h.toRingHom, fun x =>
      (congrArg g.lift (fix x)).trans (base x)⟩
    let c := a.equivFieldRange.symm.trans b.equivFieldRange
    let σ := c.liftNormal (SeparableClosure F)
    refine ⟨σ, AlgEquiv.ext fun x => g.lift.injective ?_⟩
    apply (g.intertwines σ x).trans
    exact (c.liftNormal_commutes (SeparableClosure F) (a.equivFieldRange x)).trans
      (congrArg (fun y : b.fieldRange => (y : SeparableClosure F))
        (congrArg b.equivFieldRange (a.equivFieldRange.symm_apply_apply x)))

end
end Fpt.MilneConstant.ShaTate
