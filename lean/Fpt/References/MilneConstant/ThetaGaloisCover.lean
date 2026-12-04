import Fpt.References.MilneConstant.ThetaGaloisOverlapScheme
import Fpt.References.MilneConstant.ThetaBaseChangeOverlap
import Fpt.References.MilneConstant.TateThetaGaloisModel

/-! The double overlap on a base-changed scheme is covered by the graphs
of semilinear automorphisms. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
noncomputable section
set_option quotPrecheck false

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  [FiniteDimensional k E] [IsGalois k E] (A : Over (Spec (.of k)))

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "p" => pullback.fst A.hom β
local notation "q" => pullback.snd A.hom β
local notation "D" => pullback p p

/-- The chart on the double overlap associated to a given conjugation. -/
def geometricGaloisOverlapGraph (σ : E ≃ₐ[k] E) :
    pullback A.hom β ⟶ D :=
  baseChangeOverlapGraph A.hom β (geometricGaloisSchemeMap A σ)
    (geometricGaloisSchemeMap_fst A σ)

theorem isPullback_geometricGaloisOverlapGraph (σ : E ≃ₐ[k] E) :
    IsPullback q (geometricGaloisOverlapGraph A σ)
      ((galoisScalarOverlapCover k E).f σ) (baseChangeOverlapToScalars A.hom β) := by
  refine isPullback_baseChangeOverlapGraph A.hom β _
    ?_ (geometricGaloisSchemeMap A σ) (geometricGaloisSchemeMap_fst A σ) ?_
  · rw [galoisScalarOverlapCover_f, Category.assoc, galoisScalarOverlapIso_fst]
  · rw [geometricGaloisSchemeMap_snd, galoisScalarOverlapCover_f,
      Category.assoc, galoisScalarOverlapIso_snd]
    rfl

/-- The graphs of the arithmetic semilinear maps cover the double overlap. -/
def geometricGaloisOverlapCover : Scheme.OpenCover D :=
  let U : Scheme.OpenCover D :=
    (galoisScalarOverlapCover k E).pullback₁ (baseChangeOverlapToScalars A.hom β)
  Scheme.Cover.copy U (E ≃ₐ[k] E) (fun _ => pullback A.hom β) (geometricGaloisOverlapGraph A)
    (Equiv.refl _) (fun σ => ((isPullback_geometricGaloisOverlapGraph A σ).flip).isoPullback)
    fun σ => ((isPullback_geometricGaloisOverlapGraph A σ).flip).isoPullback_hom_fst.symm

omit [FiniteDimensional k E] [IsGalois k E] in
@[reassoc (attr := simp)]
theorem geometricGaloisOverlapGraph_fst (σ : E ≃ₐ[k] E) :
    geometricGaloisOverlapGraph A σ ≫ pullback.fst p p = 𝟙 _ :=
  pullback.lift_fst _ _ _

omit [FiniteDimensional k E] [IsGalois k E] in
@[reassoc (attr := simp)]
theorem geometricGaloisOverlapGraph_snd (σ : E ≃ₐ[k] E) :
    geometricGaloisOverlapGraph A σ ≫ pullback.snd p p = geometricGaloisSchemeMap A σ :=
  pullback.lift_snd _ _ _

end
end Fpt.MilneConstant.TateGraph
