import Fpt.References.MilneConstant.ThetaSymmetricSectionInverse
import Fpt.References.MilneConstant.ThetaSymmetricBaseChange

/-! The symmetric action's linearization under Galois base change. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules
noncomputable section
universe u
set_option quotPrecheck false

private theorem naturalIsoSymm_app {C D : Type u} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) :
    e.symm.app X = (e.app X).symm :=
  rfl

private theorem inversePullbackLinearization_explicit {X : Scheme.{u}}
    (f i : X ⟶ X) (w : f ≫ i = i ≫ f) (L : X.Modules)
    (e : (Scheme.Modules.pullback f).obj L ≅ L) :
    (pullbackComp f i).app L ≪≫ (pullbackCongr w).app L ≪≫
      ((pullbackComp i f).app L).symm ≪≫ (Scheme.Modules.pullback i).mapIso e =
        inversePullbackLinearization f i w e := by
  simp only [inversePullbackLinearization, pullbackDiamondComparison, NatIso.trans_app,
    naturalIsoSymm_app, Iso.trans_assoc]

namespace TateGraph

variable {k₀ K : Type u} [Field k₀] [Field K] [Algebra k₀ K]
variable (B : Over (Spec (.of k₀))) [GrpObj B]

set_option maxHeartbeats 1500000 in
/-- For the geometric base change, the linearization in the transport
theorem is the specified Galois linearization of the symmetric bundle. -/
theorem geometricGaloisSymmetricBundleIso_eq_transport (σ : K ≃ₐ[k₀] K) (M : B.left.Modules) :
    geometricGaloisSymmetricBundleIso B σ M =
      thetaSymmetricLinearization (A := geometricConstantBaseChange (K := K) B)
        ((Scheme.Modules.pullback (pullback.fst B.hom
          (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))))).obj M)
        (geometricGaloisSchemeMap B σ) (geometricGaloisSchemeMap_inversion B σ).symm
        (geometricGaloisSchemeMap_lineBundleIso B σ M) := by
  let A := geometricConstantBaseChange (K := K) B
  let L := (Scheme.Modules.pullback (pullback.fst B.hom
    (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))))).obj M
  let f := geometricGaloisSchemeMap B σ
  let i := ι[A].left
  let e := geometricGaloisSchemeMap_lineBundleIso B σ M
  let w := (geometricGaloisSchemeMap_inversion B σ).symm
  let μIso := Functor.Monoidal.μIso (Scheme.Modules.pullback f) L (overPullback ι[A] L)
  exact congrArg (fun d => μIso.symm ≪≫ (e ⊗ᵢ d))
    (inversePullbackLinearization_explicit f i w L e)

end TateGraph

end
end Fpt.MilneConstant
