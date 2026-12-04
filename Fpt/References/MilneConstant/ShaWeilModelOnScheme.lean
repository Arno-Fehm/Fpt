import Fpt.References.MilneConstant.ShaWeilEllipticModel
import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve

/-! The curve model can retain the original scheme and a prescribed field
presentation. This lets the Picard comparisons apply to a specified projective
Weierstrass model and to morphisms whose target is that projective scheme. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicCurve
open AlgebraicCurves.Models.Proofs.CurveModel_nonempty_of_perfectField
noncomputable section
universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {Y : Scheme.{u}} [IsIntegral Y]
    (c : Y ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (e : L ≃+* Y.functionField) (he : ∀ t : k, e (algebraMap k L t) = baseToFunctionField c t)

/-- The given scheme equipped with the given function-field chart. -/
def modelOnScheme : CurveModel k L := by
  letI : Algebra k Y.functionField := (baseToFunctionField c).toAlgebra
  let j : L ≃ₐ[k] Y.functionField := AlgEquiv.ofRingEquiv (f:=e) he
  exact P2mModelK.congr j.symm (CurveModel.ofSmoothProperCurve c)

theorem modelOnScheme_curve : (modelOnScheme c e he).C = Y := rfl
theorem modelOnScheme_toBase : (modelOnScheme c e he).toBase = c := rfl
theorem modelOnScheme_field : (modelOnScheme c e he).ffEquiv = e := by
  ext x
  rfl

end
end Fpt.MilneConstant.ShaTate
