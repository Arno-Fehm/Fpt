import Fpt.References.MilneConstant.TateThetaBaseChangeSymmetry
import Fpt.References.MilneConstant.TateThetaGaloisModel
import Fpt.References.MilneConstant.TateThetaTensor

/-! The tensor with the inverse pullback commutes with ground-field extension. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (A : Over (Spec (.of k))) [GrpObj A]
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "p" => pullback.fst A.hom β
local notation "q" => pullback.snd A.hom β

/-- The ground-field tensor with the inverse pullback has the expected
geometric model, via the canonical tensor and pullback comparisons. -/
def symmetricBundleBaseChangeIso (L : A.left.Modules) :
    (Scheme.Modules.pullback p).obj (L ⊗ overPullback ι[A] L) ≅
      ((Scheme.Modules.pullback p).obj L) ⊗ overPullback ι[Aₖ] ((Scheme.Modules.pullback p).obj L) :=
  let pf := Scheme.Modules.pullback p
  let e := (pullbackComp p ι[A].left).app L ≪≫
    (pullbackCongr (geometricBaseChange_inv_fst A).symm).app L ≪≫
    ((pullbackComp ι[Aₖ].left p).app L).symm
  (Functor.Monoidal.μIso pf L (overPullback ι[A] L)).symm ≪≫ (Iso.refl (pf.obj L) ⊗ᵢ e)

/-- Semilinear scalar conjugation commutes with group inversion on the
geometric base change. -/
theorem geometricGaloisSchemeMap_inversion (σ : K ≃ₐ[k] K) :
    ι[Aₖ].left ≫ geometricGaloisSchemeMap A σ = geometricGaloisSchemeMap A σ ≫ ι[Aₖ].left := by
  apply pullback.hom_ext
  · rw [Category.assoc, geometricGaloisSchemeMap_fst, Category.assoc,
      geometricBaseChange_inv_fst A, geometricGaloisSchemeMap_fst_assoc]
  · have hinv : ι[Aₖ].left ≫ q = q := Over.w _
    rw [Category.assoc, geometricGaloisSchemeMap_snd, ← Category.assoc, hinv,
      Category.assoc, hinv, geometricGaloisSchemeMap_snd]

/-- The Galois linearization of the symmetrized bundle built as the
tensor of the Galois linearization and its inverse pullback. -/
def geometricGaloisSymmetricBundleIso (σ : K ≃ₐ[k] K) (L : A.left.Modules) :
    let M := (Scheme.Modules.pullback p).obj L
    (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).obj (M ⊗ overPullback ι[Aₖ] M) ≅
      M ⊗ overPullback ι[Aₖ] M :=
  let M := (Scheme.Modules.pullback p).obj L
  let f := geometricGaloisSchemeMap A σ
  let g := ι[Aₖ].left
  let e := geometricGaloisSchemeMap_lineBundleIso A σ L
  let eInv := (pullbackComp f g).app M ≪≫
    (pullbackCongr (geometricGaloisSchemeMap_inversion A σ).symm).app M ≪≫
    ((pullbackComp g f).app M).symm ≪≫ (Scheme.Modules.pullback g).mapIso e
  (Functor.Monoidal.μIso (Scheme.Modules.pullback f) M (overPullback ι[Aₖ] M)).symm ≪≫
    (e ⊗ᵢ eInv)

end
end Fpt.MilneConstant.TateGraph
