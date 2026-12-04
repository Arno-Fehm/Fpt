import Fpt.References.MilneConstant.IsotropicThetaImage
import Fpt.References.MilneConstant.GroundLinearizationTransport
import Fpt.References.MilneConstant.ThetaArithmeticKernelDescent
import Fpt.References.MilneConstant.ThetaGeometricOverlapAction
import Fpt.References.MilneConstant.ThetaGeometricOverlapGalois
import Fpt.References.MilneConstant.ThetaLevelSymmetricAction

/-! The canonical geometric action on a level kernel and its arithmetic linearization. -/

namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules AddCommGroup
open TatePolarizedLattice
open scoped TensorProduct

universe u

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "F" => Over.pullback β
local notation "pb" => Scheme.Modules.pullback

section SectionOnPullback

variable {A H : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [IsAbelianVariety A]
variable (i : H ⟶ A) [IsMonHom i]

local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "iₖ" => (F).map i
local notation "J" => (kernelPointMap iₖ).range
local notation "a" => pullback.fst A.hom β
local notation "M(" L ")" => (pb a).obj L
local notation "N(" L ")" => (pb a).obj (Scheme.Modules.symmetrisation (A := A) L)

set_option maxHeartbeats 800000 in
/-- The canonical symmetrized theta section, on the geometric pullback of the
actual symmetrized ground bundle. -/
def geometricGroundSymmetricThetaSection (L : A.left.Modules)
    (s : J →* ThetaGroup J M(L)) (hs : Function.RightInverse s (thetaProjection J M(L))) :
    J →* ThetaGroup J N(L) :=
  groundSymmetricSection (K := K) i L s hs

set_option maxHeartbeats 800000 in
omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
theorem geometricGroundSymmetricThetaSection_rightInverse (L : A.left.Modules)
    (s : J →* ThetaGroup J M(L)) (hs : Function.RightInverse s (thetaProjection J M(L))) :
    Function.RightInverse (geometricGroundSymmetricThetaSection (K := K) i L s hs)
      (thetaProjection J N(L)) :=
  groundSymmetricSection_rightInverse (K := K) i L s hs

end SectionOnPullback

section GeometricOverlap

variable {A B H : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [IsAbelianVariety A]
variable (i : H ⟶ A) [IsMonHom i] [Etale H.hom]
variable {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)

local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "Hₖ" => geometricConstantBaseChange (K := K) H
local notation "a" => pullback.fst A.hom β
local notation "iₖ" => (F).map i
local notation "qₖ" => (F).map q
local notation "J" => (kernelPointMap iₖ).range
local notation "τ" => (kernelPointMap iₖ).rangeRestrict
local notation "kerₖ" => isPullback_kernelPair_baseChange β i q ker
local notation "sq" => kernelTranslationOverlap i ker
local notation "sqₖ" => kernelTranslationOverlap iₖ kerₖ
local notation "tripleₖ" => schemeTripleOverlap sqₖ
local notation "Point" => (𝟙_ (Over (Spec (.of K))) ⟶ Hₖ)
local notation "M(" L ")" => (pb a).obj L
local notation "N(" L ")" => (pb a).obj (Scheme.Modules.symmetrisation (A := A) L)

local instance groundKernelBaseChangeEtale : Etale (Hₖ).hom := by
  change Etale (pullback.snd H.hom β)
  infer_instance

set_option maxHeartbeats 850000 in
/-- The restrictions of the geometric overlap to the translation graphs are those
of the canonical symmetrized theta section. -/
def HasSymmetricThetaChartRestrictions (L : A.left.Modules)
    (s : J →* ThetaGroup J M(L)) (hs : Function.RightInverse s (thetaProjection J M(L)))
    (geom : OverlapLinearization (qₖ).left sqₖ tripleₖ N(L)) : Prop :=
  ∀ z : Point,
    (pb (chosenTranslationGraph iₖ kerₖ sqₖ z)).map geom.iso.hom =
      thetaChartMap iₖ J N(L) (geometricGroundSymmetricThetaSection (K := K) i L s hs)
        (geometricGroundSymmetricThetaSection_rightInverse (K := K) i L s hs) τ
        (fun _ => rfl) kerₖ sqₖ z

set_option maxHeartbeats 1300000 in
/-- Gluing the canonical theta chart maps gives the geometric overlap for the
symmetrized ground bundle. -/
theorem exists_geometricOverlap_with_symmetricThetaCharts (L : A.left.Modules)
    (s : J →* ThetaGroup J M(L)) (hs : Function.RightInverse s (thetaProjection J M(L))) :
    ∃ geom : OverlapLinearization (qₖ).left sqₖ tripleₖ N(L),
      HasSymmetricThetaChartRestrictions (K := K) i ker L s hs geom := by
  let t := geometricGroundSymmetricThetaSection (K := K) i L s hs
  have ht := geometricGroundSymmetricThetaSection_rightInverse (K := K) i L s hs
  let charts := thetaChartMap iₖ J N(L) t ht τ (fun _ => rfl) kerₖ sqₖ
  obtain ⟨e, restricts, _⟩ :=
    existsUnique_hom_on_translation_graphs iₖ kerₖ sqₖ charts
  obtain ⟨geom, hgeom⟩ :=
    exists_geometric_overlapLinearization_of_thetaSection iₖ kerₖ sqₖ tripleₖ
      J N(L) t ht τ (fun _ => rfl) e restricts
  exact ⟨geom, fun z => hgeom.symm ▸ restricts z⟩

set_option maxHeartbeats 1100000 in
/-- The equivariance condition on the canonical scalar model used in arithmetic
descent of the overlap for the symmetrized bundle. -/
def SymmetricThetaOverlapGaloisCompatible (L : A.left.Modules)
    (geom : OverlapLinearization (qₖ).left sqₖ tripleₖ N(L)) : Prop :=
  ∀ (δ : (sqₖ).pullback ⟶ (sq).pullback)
    (h₁ : (sqₖ).p₁ ≫ a = δ ≫ (sq).p₁) (h₂ : (sqₖ).p₂ ≫ a = δ ≫ (sq).p₂)
    (hδ : IsPullback δ ((sqₖ).p₁ ≫ (Aₖ).hom) ((sq).p₁ ≫ A.hom) β) (σ : K ≃ₐ[k] K),
    let D := Over.mk ((sq).p₁ ≫ A.hom)
    let e := geometricOverlapCanonicalIso q.left (qₖ).left a sq sqₖ A.hom (Aₖ).hom
      δ h₁ h₂ L.symmetrisation hδ geom.iso
    (pb (geometricGaloisSchemeMap D σ)).map e.hom ≫
        (geometricGaloisSchemeMap_lineBundleIso D σ ((pb (sq).p₂).obj L.symmetrisation)).hom =
      (geometricGaloisSchemeMap_lineBundleIso D σ ((pb (sq).p₁).obj L.symmetrisation)).hom ≫ e.hom

set_option maxHeartbeats 1100000 in
/-- Compatibility for all canonical symmetrized theta overlaps of this kernel pair. -/
def SymmetricThetaChartCompatibilityAt (L : A.left.Modules) : Prop :=
  ∀ (s : J →* ThetaGroup J M(L)) (hs : Function.RightInverse s (thetaProjection J M(L)))
    (geom : OverlapLinearization (qₖ).left sqₖ tripleₖ N(L)),
    HasSymmetricThetaChartRestrictions (K := K) i ker L s hs geom →
    SymmetricThetaOverlapGaloisCompatible (K := K) i ker L geom

set_option maxHeartbeats 1300000 in
omit [CharP k 3] [IsAlgClosed K] [IsMonHom i] [Etale H.hom] in
private theorem descendSymmetricThetaOverlap [IsFinite q.left]
    (L : A.left.Modules) [L.IsInvertible]
    (geom : OverlapLinearization (qₖ).left sqₖ tripleₖ N(L))
    (compatible : SymmetricThetaOverlapGaloisCompatible (K := K) i ker L geom) :
    HasGroundKernelLinearization q L.symmetrisation := by
  have : L.symmetrisation.IsInvertible :=
    inferInstanceAs (Scheme.Modules.tensorObj L (overPullback ι[A] L)).IsInvertible
  exact hasGroundKernelLinearization_of_galoisCompatible (K := K) i ker
    L.symmetrisation geom compatible

set_option maxHeartbeats 1300000 in
omit [CharP k 3] [IsAlgClosed K] [Etale H.hom] in
private theorem groundLinearization_of_symmetricThetaCharts [IsFinite q.left]
    (L : A.left.Modules) [L.IsInvertible]
    (compatibility : SymmetricThetaChartCompatibilityAt (K := K) i ker L)
    (s : J →* ThetaGroup J M(L)) (hs : Function.RightInverse s (thetaProjection J M(L)))
    (geometric : ∃ geom : OverlapLinearization (qₖ).left sqₖ tripleₖ N(L),
      HasSymmetricThetaChartRestrictions (K := K) i ker L s hs geom) :
    HasGroundKernelLinearization q L.symmetrisation := by
  obtain ⟨geom, charts⟩ := geometric
  have invariant := compatibility s hs geom charts
  exact descendSymmetricThetaOverlap (K := K) i ker L geom invariant

end GeometricOverlap

set_option maxHeartbeats 1100000 in
/-- The compatibility input concerns only geometric overlaps with the actual
symmetrized theta chart maps. -/
def GaloisCompatibilityOfSymmetricThetaCharts (k K : Type u) [Field k] [CharP k 3]
    [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K] : Prop :=
  ∀ {A B H : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [IsAbelianVariety A]
    (i : H ⟶ A) [IsMonHom i] [Mono i] [IsFiniteEtale H.hom] {q : A ⟶ B} [IsFinite q.left]
    (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
    (L : A.left.Modules) [L.IsInvertible],
    SymmetricThetaChartCompatibilityAt (K := K) i ker L

variable [CharP K 3]

set_option maxHeartbeats 2000000 in
private theorem groundLinearization_forThetaKernel
    (compatibility : GaloisCompatibilityOfSymmetricThetaCharts k K)
    {A B H : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [IsAbelianVariety A]
    (i : H ⟶ A) [IsMonHom i] [Mono i] [IsFiniteEtale H.hom]
    (q : A ⟶ B) [IsFinite q.left]
    (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
    (L : A.left.Modules) [L.IsInvertible] (symm : Nonempty (overPullback ι[A] L ≅ L))
    (W : Submodule ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] T (Gp (K := K) A)))
    (isotropic : ∀ x ∈ W, ∀ y ∈ W, groundThetaScalar (K := K) A L symm x y = 0)
    (n : ℕ) (himage : ∀ x : Gp (K := K) A,
      x ∈ levelImage W n ↔ ∃ z : GPoint (k := k) (K := K) ⟶ H, z ≫ i = x.toMul) :
    HasGroundKernelLinearization q (L.symmetrisation.tensorPow (2^n)) := by
  obtain ⟨s, hs⟩ :=
    exists_geometric_thetaSection_of_levelImage (K := K) i L symm W n himage isotropic
  let N := L.tensorPow (2^n)
  have atKernel : SymmetricThetaChartCompatibilityAt (K := K) i ker N :=
    compatibility i ker N
  have geometric := exists_geometricOverlap_with_symmetricThetaCharts (K := K) i ker N s hs
  have lin : HasGroundKernelLinearization q N.symmetrisation :=
    groundLinearization_of_symmetricThetaCharts (K := K) i ker N atKernel s hs geometric
  exact lin.ofIso (symmetrisationTensorPowerIso (A := A) L (2^n))

set_option maxHeartbeats 1500000 in
/-- A level kernel receives the symmetrized ground action once the canonical
geometric theta chart maps are Galois compatible. -/
theorem linearizesIsotropicTheta_of_symmetricThetaChartCompatibility
    (compatibility : GaloisCompatibilityOfSymmetricThetaCharts k K) :
    LinearizesIsotropicTheta k K := by
  intro A _ _ L _ symm W isotropic n B _ _ q _ presented
  obtain ⟨H, hg, i, finite, hom, mono, _, ker, himage⟩ := presented
  let : GrpObj H := hg
  have : IsFiniteEtale H.hom := finite
  have : IsMonHom i := hom
  have : Mono i := mono
  have : IsFinite q.left := IsIsogeny.isFinite q
  exact groundLinearization_forThetaKernel (K := K) compatibility i q ker L symm W isotropic n himage

end

end Fpt.MilneConstant.TateGraph
