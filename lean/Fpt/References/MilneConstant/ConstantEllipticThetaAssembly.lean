import Fpt.References.MilneConstant.ArithmeticLagrangianImage
import Fpt.References.MilneConstant.MixedEllipticImage
import Fpt.References.MilneConstant.MixedRationalSaturation

/-! Recovering the mixed Tate homomorphism of the constant elliptic curve from
arithmetic theta linearizations on the eightfold product. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry Fpt.CharThree Fpt.EllipticReduction
open MonoidalCategory ShaTate TateGraph
open scoped TensorProduct

noncomputable section
private local instance ellipticCurve (k : Type) [Field k] [CharP k 3] :
    (constantModel k).IsElliptic := shortModel_elliptic one_ne_zero

attribute [local instance] ShaTate.constantProjectiveIsAbelian

variable (lin : ∀ (k K : Type) [Field k] [Fintype k] [CharP k 3] [Field K] [CharP K 3]
  [Algebra k K] [IsAlgClosed K] [IsSepClosure k K], LinearizesIsotropicTheta k K)

include lin in
set_option maxHeartbeats 900000 in
/-- The ground-field theta linearization on isotropic level kernels implies the
rational Tate comparison for every finite constant field of characteristic three. -/
theorem constantEllipticRationalTateSpan_of_linearizesIsotropicTheta :
    ConstantEllipticRationalTateSpan := by
  intro k K _ _ _ _ _ _ _ J _ _
  intro E u equivariant
  let : Algebra (ZMod 3) k := ZMod.algebra k 3
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  have eqQ (σ : K ≃ₐ[k] K) x :
      u.baseChange ℚ_[2] (rationalGeometricPointAction E σ x) =
        rationalGeometricPointAction J σ (u.baseChange ℚ_[2] x) := by
    with_reducible exact rationalTateMap_equivariant_of_integral (E := E) (J := J) (K := K) u equivariant σ x
  obtain ⟨Z, hG, hA, D, p, hp, im, realized⟩ :=
    projectedTateImage_of_equivariant_graph (K := K) (lin k K) E J (u.baseChange ℚ_[2]) eqQ
  with_reducible
    exact mixed_elliptic_of_projected_image (k := k) (K := K) Z J (u.baseChange ℚ_[2]) D p hp im realized

include lin in
/-- The ground-field theta input supplies the mixed-Hom statement used in Section 3. -/
theorem constantEllipticMixedHom_of_linearizesIsotropicTheta : ConstantEllipticMixedHom :=
  constantEllipticMixedHom_of_rationalTateSpan
    (constantEllipticRationalTateSpan_of_linearizesIsotropicTheta lin)

end
end Fpt.MilneConstant
