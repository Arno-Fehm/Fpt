import Fpt.References.MilneConstant.ThetaGroundKernelAction
import Fpt.References.MilneConstant.ThetaSymmetricGaloisNaturality

/-! Galois compatibility of the geometric theta overlap gives the ground kernel action. -/

namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules

universe u

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false

/-- The canonical tensor comparison intertwines the two scalar Galois maps. -/
def SymmetricBundleSemilinearNaturality (k K : Type u) [Field k] [Field K] [Algebra k K] : Prop :=
  ∀ (A : Over (Spec (.of k))) [GrpObj A] (σ : K ≃ₐ[k] K) (L : A.left.Modules),
    (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).map
        (symmetricBundleBaseChangeIso (K := K) A L).hom ≫
      (geometricGaloisSymmetricBundleIso A σ L).hom =
    (geometricGaloisSchemeMap_lineBundleIso A σ L.symmetrisation).hom ≫
      (symmetricBundleBaseChangeIso (K := K) A L).hom

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]

section Kernel

variable {A B H : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [IsAbelianVariety A]
variable (i : H ⟶ A) [IsMonHom i] [Etale H.hom] {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "F" => Over.pullback β
local notation "p" => pullback.fst A.hom β
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "iₖ" => (F).map i
local notation "qₖ" => (F).map q
local notation "J" => (kernelPointMap iₖ).range
local notation "kerₖ" => isPullback_kernelPair_baseChange β i q ker
local notation "sq" => kernelTranslationOverlap i ker
local notation "sqₖ" => kernelTranslationOverlap iₖ kerₖ
local notation "M(" L ")" => (Scheme.Modules.pullback p).obj L
local notation "N(" L ")" => (Scheme.Modules.pullback p).obj (Scheme.Modules.symmetrisation (A := A) L)

set_option maxHeartbeats 1500000 in
set_option linter.defProp false in
private def symmetricThetaChartGalois
    (naturality : SymmetricBundleSemilinearNaturality k K) (L : A.left.Modules) [L.IsInvertible]
    (s : J →* ThetaGroup J M(L)) (hs : Function.RightInverse s (thetaProjection J M(L)))
    (geom : OverlapLinearization (qₖ).left sqₖ (schemeTripleOverlap sqₖ) N(L))
    (charts : HasSymmetricThetaChartRestrictions (K := K) i ker L s hs geom)
    (δ : (sqₖ).pullback ⟶ (sq).pullback)
    (h₁ : (sqₖ).p₁ ≫ p = δ ≫ (sq).p₁) (h₂ : (sqₖ).p₂ ≫ p = δ ≫ (sq).p₂)
    (hδ : IsPullback δ ((sqₖ).p₁ ≫ (Aₖ).hom) ((sq).p₁ ≫ A.hom) β) (σ : K ≃ₐ[k] K) :=
  let S := geometricGroundSymmetricThetaSection (K := K) i L s hs
  have hS := geometricGroundSymmetricThetaSection_rightInverse (K := K) i L s hs
  have canonical : S = groundSymmetricSection (K := K) i L s hs := rfl
  geometricOverlapCanonicalIso_galois_of_symmetric (K := K) i ker sq sqₖ δ h₁ h₂
    L hδ s hs S hS canonical geom.iso (fun ρ => naturality A ρ L) charts σ

set_option maxHeartbeats 2400000 in
private theorem symmetricThetaChartCompatibilityAt_of_semilinearNaturality
    (naturality : SymmetricBundleSemilinearNaturality k K) (L : A.left.Modules) [L.IsInvertible] :
    SymmetricThetaChartCompatibilityAt (K := K) i ker L := by
  intro s hs geom charts
  unfold SymmetricThetaOverlapGaloisCompatible
  exact symmetricThetaChartGalois (K := K) i ker naturality L s hs geom charts

end Kernel

set_option maxHeartbeats 1000000 in
/-- The canonical theta charts give the required overlap compatibility once the
ground-field symmetrization comparison is semilinear. -/
theorem galoisCompatibilityOfSymmetricThetaCharts_of_semilinearNaturality
    (naturality : SymmetricBundleSemilinearNaturality k K) :
    GaloisCompatibilityOfSymmetricThetaCharts k K := by
  intro A B H _ _ _ i _ _ _ q _ ker L _
  exact symmetricThetaChartCompatibilityAt_of_semilinearNaturality (K := K) i ker naturality L

variable [CharP K 3]

/-- At every isotropic theta level, the canonical action descends once the
symmetrization comparison is compatible with scalar Galois descent. -/
theorem linearizesIsotropicTheta_of_symmetrisationNaturality
    (naturality : SymmetricBundleSemilinearNaturality k K) : LinearizesIsotropicTheta k K :=
  linearizesIsotropicTheta_of_symmetricThetaChartCompatibility
    (galoisCompatibilityOfSymmetricThetaCharts_of_semilinearNaturality naturality)

/-- The canonical symmetrized theta action descends on every isotropic level kernel. -/
theorem linearizesIsotropicTheta_canonical : LinearizesIsotropicTheta k K :=
  linearizesIsotropicTheta_of_symmetrisationNaturality
    (fun A _ σ L => symmetricBundleBaseChangeIso_semilinear A σ L)

end

end Fpt.MilneConstant.TateGraph
