import Fpt.References.MilneConstant.ShaAlgebraicPicard
import Fpt.References.MilneConstant.ShaWeilDividedOrder

/-! The Kummer character of a nonconstant elliptic point of a curve's
function field. Its Picard coordinates are line bundles of the pulled-back point divisors,
with their full ramification multiplicities. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open WeierstrassCurve TauCeti
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {κ : Type} [Field κ] [IsAlgClosed κ] (C : Scheme.{0}) [C.Over (Spec (.of κ))]
    [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of κ))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]
    (W : WeierstrassCurve κ) [W.IsElliptic]
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "L" => W.toAffine.FunctionField
local notation "V" => Submodule.torsionBy ℤ W.toAffine.Point
variable [Algebra κ C.functionField] [Algebra κ (SeparableClosure C.functionField)]
  [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]

private theorem ellipticPullback_integral (hF : TauCeti.IsFunctionField κ F)
    (j : (L) →ₐ[κ] F) : letI := j.toAlgebra; Algebra.IsIntegral (L) F := by
  let := j.toAlgebra
  have : IsScalarTower κ (L) F := IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  exact (W.toAffine.isFunctionField.isAlgebraic_of_isFunctionField hF).isIntegral

theorem exists_picard_coordinates_of_elliptic_point (j : (L) →ₐ[κ] F)
    (hF : TauCeti.IsFunctionField κ F) (constants : algebraMap κ F = (C ↘ Spec (.of κ)).functionFieldConstants)
    (N : ℕ) [NeZero N] (hN : (N:κ) ≠ 0) {ζ : κˣ} (prim : IsPrimitiveRoot ζ N) :
    ∃ (p : ((W⁄Ω).toAffine.Point)) (χ : Gal(Ω/F) → V (N:ℤ)), IsGenericDivision W (N:ℤ) j p χ ∧
      ∀ T : V (N:ℤ), ∃ (B : C.Divisor)
        (f : KummerFunction C.div (algebraMap κ Ω (ζ:κ)) (fun σ => weilCoordinate W hN prim T (χ σ))),
        ((ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C N hN) (QuotientAddGroup.mk' _ f.function)).val =
          Scheme.Divisor.toPic κ C B ∧
        letI := j.toAlgebra
        letI : IsScalarTower κ (L) F := IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
        letI : Algebra.IsIntegral (L) F := ellipticPullback_integral C W hF j
        ∀ x : closedPoints C, ∃ w : AlgebraicCurve.Place κ F,
          (∀ a : Fˣ, w.ord (a:F) = C.ord (a:F) x) ∧
          B x = w.ramificationIndex («F»:=L) *
            (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (W.toAffine.pointEquivDegreeOnePlace T.val).val -
              TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (Place.infinity W.toAffine)).coeff
                (tauPlace (w.restrict (L))) := by
  have hj := ellipticPullback_integral C W hF j
  obtain ⟨p,χ,hp,reps⟩ := exists_algebraic_Kummer_coordinates C W N hN prim constants j hj
  refine ⟨p,χ,hp,fun T => ?_⟩
  obtain ⟨v,f,hdiv,hf⟩ := reps T
  letI := j.toAlgebra
  haveI : IsScalarTower κ (L) F := IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  haveI : Algebra.IsIntegral (L) F := hj
  obtain ⟨B,hB,coeff⟩ := divided_pullback_coefficients C constants W.toAffine.isFunctionField
    (NeZero.ne N) v _ hdiv
  refine ⟨B,f,ShaExt.geometricKummerPic_divisor C N hN f.function B ?_,coeff⟩
  exact hB.trans (congrArg C.div (congrArg Additive.ofMul hf.symm))

end
end Fpt.MilneConstant.ShaTate
