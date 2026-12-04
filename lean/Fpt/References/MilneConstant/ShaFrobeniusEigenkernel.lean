import Fpt.References.MilneConstant.FrobeniusScalarSubgroup
import Fpt.References.MilneConstant.ShaArithmeticWeilMonodromy

/-! The characteristic-three constant-curve obstruction only involves the
kernel of squared Frobenius minus the elliptic scalar, even when the
Jacobian of the splitting curve has arbitrary genus. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField TateGraph
noncomputable section
set_option quotPrecheck false
variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
    [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
    [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "κ" => separableClosure k (SeparableClosure D)
local notation "c₀" => algebraicClosure k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "W" => constantModel (κ)
attribute [local instance] arithmeticWeilScalar arithmeticWeilClosed arithmeticWeilChar arithmeticWeilElliptic arithmeticWeilDecider arithmeticWeilBase
local instance : Finite (c₀) := finite_fullConstants k D

set_option maxHeartbeats 850000 in
/-- Each arithmetic Sha tower has a detecting dyadic linear map to the Tate module
of the represented Frobenius kernel of the actual arithmetic Jacobian. In particular,
if this kernel has finitely many geometric points, the arithmetic Tate module vanishes. -/
theorem constantSha_detected_by_frobenius_kernel :
    ∃ (J : Over (Spec (.of (c₀)))) (_ : CommGrpObj J) (_ : IsAbelianVariety J)
      (rep : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J) (r : ℤ),
      IsPicardZeroMul _ rep ∧ r ≠ 1 ∧
        (∀ t : tateModule 2 (absoluteSha k (constantModel D)),
          ∃ U : tateModule 2 (W).toAffine.Point →ₗ[ℤ_[2]]
            tateModule 2 (eigenkernelPoints (K:=(κ)) J 2 r), U = 0 → t = 0) ∧
        (Finite (GPoint (k:=(c₀)) (K:=(κ)) ⟶ scalarSubgroup J 2 r) →
          Subsingleton (tateModule 2 (absoluteSha k (constantModel D)))) := by
  obtain ⟨J,gJ,rep,e,s,r,hr,proper,smooth,integral,pic,power,_,produce⟩ :=
    constantSha_weil_jacobian k D
  letI : IsIntegral J.left := GeometricallyIntegral.isIntegral_of_subsingleton J.hom
  letI : Smooth J.hom := SmoothOfRelativeDimension.smooth (Scheme.arithmeticGenus (c₀) (M₀).C) J.hom
  letI : IsAbelianVariety J := {}
  let H := eigenkernelPoints (K:=(κ)) J 2 r
  have detect (t : tateModule 2 (absoluteSha k (constantModel D))) :
      ∃ U : tateModule 2 (W).toAffine.Point →ₗ[ℤ_[2]] tateModule 2 H, U=0 → t=0 := by
    obtain ⟨z,ζ,prim,P,L,rep',square,coords,eigen,eqv,zero⟩ := produce t
    exact eigenkernel_detector J 2 r (geometricConstantRestriction k D s) power L eigen zero
  refine ⟨J,gJ,inferInstance,rep,r,pic,hr,detect,fun h => ?_⟩
  letI : Subsingleton (tateModule 2 H) := finite_scalarSubgroup_tate_zero J 2 r h
  apply (subsingleton_iff_forall_eq 0).2
  intro t
  obtain ⟨U,hU⟩ := detect t
  exact hU (Subsingleton.elim _ _)

end
end Fpt.MilneConstant.ShaTate
