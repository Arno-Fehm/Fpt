import Fpt.References.MilneConstant.TateThetaGaloisFinite

/-! Compatibility of Galois conjugation with the base translations of theta lifts. -/

namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules

universe u
noncomputable section

namespace TateGraph

set_option quotPrecheck false

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "P" => (𝟙_ (Over (Spec (.of K))) ⟶ Aₖ)

/-- The Galois-conjugate point translates compatibly across the semilinear map. -/
theorem geometricSectionsGalois_translate (σ : K ≃ₐ[k] K) (x : P) :
    (translateSection (geometricSectionsGalois A σ x)).left ≫ geometricGaloisSchemeMap A σ =
      geometricGaloisSchemeMap A σ ≫ (translateSection x).left := by
  let e := geometricSections (K := K) A
  let y := e.symm (Additive.ofMul x)
  have hy : (e y).toMul = x := congrArg Additive.toMul (e.apply_symm_apply _)
  change (translateSection (e (pointAction A σ y)).toMul).left ≫ geometricGaloisSchemeMap A σ =
    geometricGaloisSchemeMap A σ ≫ (translateSection x).left
  rw [← hy]
  exact geometricGaloisSchemeMap_translate A σ y

end TateGraph
end
end Fpt.MilneConstant
