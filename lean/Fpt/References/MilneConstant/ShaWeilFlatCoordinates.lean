import Fpt.References.MilneConstant.ShaWeilFlatField
import Fpt.References.MilneConstant.ShaWeilEllipticPicard
import Fpt.References.MilneConstant.ShaAlgebraicPicard

/-! For a nonconstant curve map, the actual elliptic division character
is detected by the pullbacks of the elliptic point line bundles. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open WeierstrassCurve Fpt.MilneConstant.ShaExt
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
variable {k : Type} [Field k] [IsAlgClosed k] (W : WeierstrassCurve k) [W.IsElliptic]
    (M : AlgebraicCurve.CurveModel k W.toAffine.FunctionField)
    {C : Scheme.{0}} [C.Over (Spec (.of k))] [IsIntegral C] [IsNoetherian C]
    [IsCurve (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))]
    (q : C ⟶ M.C) [IsFinite q] [Flat q] [q.IsOver (Spec (.of k))]
    [Algebra k C.functionField] [Algebra k (SeparableClosure C.functionField)]
    [IsScalarTower k C.functionField (SeparableClosure C.functionField)]
    (constants : algebraMap k C.functionField = (C ↘ Spec (.of k)).functionFieldConstants)
local notation "Ω" => SeparableClosure C.functionField
local notation "Tors" m => Submodule.torsionBy ℤ W.toAffine.Point (m:ℤ)

/-- All Weil coordinates of a single geometric division point, as actual
pullbacks in the geometric Picard group of the source. -/
theorem exists_flatModel_divisionCoordinates (hC : TauCeti.IsFunctionField k C.functionField)
    (N : ℕ) [NeZero N] (hN : (N:k) ≠ 0) {ζ : kˣ} (prim : IsPrimitiveRoot ζ N) :
    ∃ (P : (W⁄Ω).toAffine.Point) (δ : Gal(Ω/C.functionField) → Tors N),
      IsGenericDivision W (N:ℤ) (flatModelFunctionFieldMap M q constants) P δ ∧
        ∀ T : Tors N, ∃ f : KummerFunction C.div (algebraMap k Ω (ζ:k)) (fun σ => weilCoordinate W hN prim T (δ σ)),
          ((geometricUnramifiedPowersEquivPic C N hN) (QuotientAddGroup.mk' _ f.function)).val =
            (Pic.mapHom q).toAdditive ((ellipticPointPicard W M T.val).val) := by
  let j := flatModelFunctionFieldMap M q constants
  have int : letI := j.toAlgebra; Algebra.IsIntegral W.toAffine.FunctionField C.functionField := by
    letI := j.toAlgebra
    have : IsScalarTower k W.toAffine.FunctionField C.functionField :=
      IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
    exact (W.toAffine.isFunctionField.isAlgebraic_of_isFunctionField hC).isIntegral
  obtain ⟨P,δ,hP,h⟩ := exists_algebraic_Kummer_coordinates C W N hN prim constants j int
  refine ⟨P,δ,hP,fun T => ?_⟩
  obtain ⟨a,f,ha,hf⟩ := h T
  rw [← WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero,
    ← WeierstrassCurve.Affine.Point.zero_def,natCast_zsmul] at ha
  obtain ⟨g,hg,hPic⟩ := modelKummerClass_picard M W.toAffine.isFunctionField N hN a _ ha
  have point : ((geometricUnramifiedPowersEquivPic M.C N hN) (QuotientAddGroup.mk' _ g)).val =
      (ellipticPointPicard W M T.val).val := by
    rw [hPic,modelClassPicard_apply,map_sub,modelDivisorEquiv_ofPoint,modelDivisorEquiv_ofPoint,ellipticPointPicard_apply]
    rfl
  refine ⟨f, ?_⟩
  rw [← point]
  apply Eq.symm
  apply flat_pullback_Kummer_picard q N hN g f.function
  rw [hg]
  apply Additive.toMul.injective
  exact hf

end
end Fpt.MilneConstant.ShaTate
