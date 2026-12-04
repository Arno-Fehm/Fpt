import Fpt.References.MilneConstant.ThetaSymmetricTensorNaturality
import Fpt.References.MilneConstant.ThetaSymmetricBaseChange

/-! The canonical comparison for symmetrization respects actual scalar descent. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory MonObj GrpObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace TateGraph

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (A : Over (Spec (.of k))) [GrpObj A]

set_option maxHeartbeats 250000 in
/-- The specific geometric symmetrization comparison intertwines the canonical
Galois linearization from the ground field with the tensor Galois linearization. -/
theorem symmetricBundleBaseChangeIso_semilinear (σ : K ≃ₐ[k] K) (L : A.left.Modules) :
    (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).map
        (symmetricBundleBaseChangeIso (K := K) A L).hom ≫
        (geometricGaloisSymmetricBundleIso A σ L).hom =
      (geometricGaloisSchemeMap_lineBundleIso A σ L.symmetrisation).hom ≫
        (symmetricBundleBaseChangeIso (K := K) A L).hom := by
  let β := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let p := pullback.fst A.hom β
  let g := geometricGaloisSchemeMap A σ
  let i := ι[geometricConstantBaseChange (K := K) A].left
  let j := ι[A].left
  exact pullbackSymmetricTensor_semilinear_explicit p g i j (geometricGaloisSchemeMap_fst A σ)
    (geometricGaloisSchemeMap_inversion A σ).symm (geometricBaseChange_inv_fst A).symm L

end TateGraph

end
end Fpt.MilneConstant
