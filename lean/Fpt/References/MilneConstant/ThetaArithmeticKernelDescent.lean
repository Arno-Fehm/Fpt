import Fpt.References.MilneConstant.ThetaArithmeticOverlapDescent
import Fpt.References.MilneConstant.ThetaKernelScalarProjection

/-! Arithmetic descent for the geometric linearization of a finite quotient's actual kernel. -/

namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
variable {A B H : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [IsAbelianVariety A]
variable {q : A ⟶ B} [IsFinite q.left] (i : H ⟶ A)
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "F" => Over.pullback β
local notation "a" => pullback.fst A.hom β
local notation "b" => pullback.fst B.hom β
local notation "s" => kernelTranslationOverlap i ker
local notation "q'" => (F).map q
local notation "s'" => kernelTranslationOverlap ((F).map i) (isPullback_kernelPair_baseChange β i q ker)
local notation "x'" => ((F).obj A).hom
local notation "pb" => Scheme.Modules.pullback
local notation "D" => Over.mk ((s).p₁ ≫ A.hom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A geometrically equivariant linearization of the translated kernel pair
descends to a linearization of the ground line bundle. -/
theorem hasGroundKernelLinearization_of_galoisCompatible
    (L : A.left.Modules) [L.IsInvertible]
    (geom : OverlapLinearization (q').left (s') (schemeTripleOverlap (s')) ((pb a).obj L))
    (compatible : ∀ (δ : (s').pullback ⟶ (s).pullback)
      (h₁ : (s').p₁ ≫ a = δ ≫ (s).p₁) (h₂ : (s').p₂ ≫ a = δ ≫ (s).p₂)
      (hδ : IsPullback δ ((s').p₁ ≫ x') ((s).p₁ ≫ A.hom) β) (σ : K ≃ₐ[k] K),
      let E := geometricOverlapCanonicalIso q.left (q').left a (s) (s') A.hom x'
        δ h₁ h₂ L hδ geom.iso
      (pb (geometricGaloisSchemeMap D σ)).map E.hom ≫
          (geometricGaloisSchemeMap_lineBundleIso D σ ((pb (s).p₂).obj L)).hom =
        (geometricGaloisSchemeMap_lineBundleIso D σ ((pb (s).p₁).obj L)).hom ≫ E.hom) :
    HasGroundKernelLinearization q L := by
  obtain ⟨δ, h₁, h₂, hδ⟩ := exists_kernelScalarProjection (K := K) i ker
  have props := kernelOverlap_compact_separated i ker
  let : CompactSpace (s).pullback := props.1
  let : IsSeparated ((s).p₁ ≫ A.hom) := props.2
  exact ⟨H, inferInstance, i, ker,
    nonempty_overlapLinearization_of_galoisCompatible q.left (q').left a b
      (isPullback_scalarProjection (K := K) q).w (s) (s') (schemeTripleOverlap (s))
      (schemeTripleOverlap (s')) A.hom x' δ h₁ h₂ L
      (IsPullback.of_hasPullback A.hom β) hδ geom (compatible δ h₁ h₂ hδ)⟩

end
end Fpt.MilneConstant.TateGraph
