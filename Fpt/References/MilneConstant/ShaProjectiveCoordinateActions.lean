import Fpt.References.MilneConstant.ModelChangePoints
import Fpt.References.MilneConstant.ShaWeilAffineChartSection

/-! Projective coordinate changes on the geometric sections of the
Weierstrass curve, including its section at infinity. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry WeierstrassCurve
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k]

def variableChangeSchemeIso (W V : WeierstrassCurve k) (c : VariableChange k) (hc : c • W = V) :
    V.projModel ≅ W.projModel :=
  eqToIso (congrArg projModel hc.symm) ≪≫ W.projModelVariableChangeIso c

theorem variableChangeSchemeIso_over (W V : WeierstrassCurve k) (c : VariableChange k) (hc : c • W = V) :
    (variableChangeSchemeIso W V c hc).hom ≫ W.projModelOver = V.projModelOver := by
  subst V
  simp [variableChangeSchemeIso]

theorem variableChangeSchemeIso_inv_over (W V : WeierstrassCurve k) (c : VariableChange k) (hc : c • W = V) :
    (variableChangeSchemeIso W V c hc).inv ≫ V.projModelOver = W.projModelOver := by
  let e := variableChangeSchemeIso W V c hc
  calc
    _ = e.inv ≫ (e.hom ≫ W.projModelOver) :=
      congrArg (e.inv ≫ ·) (variableChangeSchemeIso_over W V c hc).symm
    _ = _ := by rw [← Category.assoc,e.inv_hom_id,Category.id_comp]

private theorem affineSection_zero (W : WeierstrassCurve k) [W.IsElliptic] :
    (W.projModelPointsEquiv.symm 0).val = W.projModelZero :=
  congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_eq.mpr W.projModelPointsEquiv_projModelZero.symm)

/-- The projective isomorphism induces on geometric sections the usual
coordinate change of affine elliptic points. -/
theorem variableChange_section (W V : WeierstrassCurve k) [W.IsElliptic] [V.IsElliptic]
    (c : VariableChange k) (hV : c • W = V) (P : V.toAffine.Point) :
    (V.projModelPointsEquiv.symm P).val ≫
      (eqToIso (congrArg projModel hV.symm) ≪≫ W.projModelVariableChangeIso c).hom =
      (W.projModelPointsEquiv.symm (modelPoints c hV P)).val := by
  subst V
  cases P with
  | zero =>
    change ((c • W).projModelPointsEquiv.symm 0).val ≫ _ =
      (W.projModelPointsEquiv.symm (modelPoints c (rfl : c • W = c • W) 0)).val
    rw [(modelPoints c (rfl : c • W = c • W)).map_zero,affineSection_zero,affineSection_zero]
    simp
  | some x y h =>
    obtain ⟨h',eq⟩ := modelPoints_some c rfl h
    rw [eq,affinePointSection_eq_equiv,affinePointSection_eq_equiv]
    simp

end
end Fpt.MilneConstant.ShaTate
