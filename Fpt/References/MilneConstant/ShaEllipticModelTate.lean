import Fpt.References.MilneConstant.ShaTatePicardPullbacks
import Fpt.References.MilneConstant.ShaPicardTateJacobian

/-! For a curve geometrically isomorphic to the elliptic Weierstrass curve,
one pullback identifies its entire Picard Tate module with the elliptic
Tate module. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
variable {k : Type} [Field k] [IsAlgClosed k]
variable (W : WeierstrassCurve k) [W.IsElliptic]
variable (Y : AlgebraicCurve.CurveModel k W.toAffine.FunctionField)
variable {C : Scheme.{0}} [C.Over (Spec (.of k))] (q : C ≅ Y.C)
local notation "R" => ℤ_[2]
local notation "T" => tateModule 2
local notation "E" => W.toAffine.Point

private def picPullEquiv : Additive Y.C.Pic ≃+ Additive C.Pic where
  toFun := (Pic.mapHom q.hom).toAdditive
  invFun := (Pic.mapHom q.inv).toAdditive
  left_inv x := congrArg Additive.ofMul (by
    change Pic.map q.inv (Pic.map q.hom x.toMul) = x.toMul
    rw [← Pic.map_comp,q.inv_hom_id,Pic.map_id])
  right_inv x := congrArg Additive.ofMul (by
    change Pic.map q.hom (Pic.map q.inv x.toMul) = x.toMul
    rw [← Pic.map_comp,q.hom_inv_id,Pic.map_id])
  map_add' := map_add _

private def degreeKernelEquiv (B : Type*) [CommGroup B] (d : B →* Multiplicative ℤ) :
    d.toAdditive.ker ≃+ Additive d.ker where
  toFun a := Additive.ofMul ⟨a.val.toMul,a.property⟩
  invFun x := ⟨Additive.ofMul x.toMul.val,x.toMul.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Every Tate coordinate has degree zero, hence the inclusion of elliptic
point divisor classes is already an isomorphism on integral Tate modules. -/
def ellipticModelTateEquiv : T (E) ≃ₗ[R] T (Additive C.Pic) :=
  ((tateModule.congr ((ellipticPointPicard W Y).trans
    (degreeKernelEquiv _ (picDegreeHom k Y.C)))).trans
      (ShaExt.tateDegreeZero (picDegreeHom k Y.C)).symm).trans
      (tateModule.congr (picPullEquiv W Y q))

omit [C.Over (Spec (.of k))] in
theorem ellipticModelTateEquiv_apply (x : T (E)) :
    ellipticModelTateEquiv W Y q x = tateModule.map (curvePullbackPoint W Y C q.hom) x := rfl

end
end Fpt.MilneConstant.ShaTate
