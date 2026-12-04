import Fpt.References.MilneConstant.ThetaChartLift
import Fpt.References.MilneConstant.ThetaOverlapChartGalois
import Fpt.References.MilneConstant.ThetaKernelPointGalois
import Fpt.References.MilneConstant.GroundPolarizedQuotient
import Fpt.References.MilneConstant.ThetaGeometricKernelPair

/-! Galois compatibility of the geometric overlap isomorphism of the symmetrized theta action. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

private theorem inverse_comm {C : Type*} [Category C] (P : C ⥤ C) {M N : C} (c : M ≅ N)
    (d : P.obj M ⟶ M) (a : P.obj N ⟶ N) (h : P.map c.hom ≫ a = d ≫ c.hom) :
    P.map c.inv ≫ d = a ≫ c.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← h, ← Category.assoc, ← P.map_comp, c.inv_hom_id,
    P.map_id, Category.id_comp]

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [IsAbelianVariety A]
variable (i : H ⟶ A) [IsMonHom i] {q : A ⟶ B}

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "Hₖ" => geometricConstantBaseChange (K := K) H
local notation "p" => pullback.fst A.hom β
local notation "F" => Scheme.Modules.pullback p
local notation "pb" => Scheme.Modules.pullback
local notation "iₖ" => (Over.pullback β).map i
local notation "qₖ" => (Over.pullback β).map q
local notation "J" => (kernelPointMap iₖ).range

/-- The comparison of the geometric symmetrization with the pullback of the ground-field
symmetrization. -/
def groundSymmetricIso (L : A.left.Modules) :
    ((F).obj L ⊗ overPullback ι[Aₖ] ((F).obj L)) ≅ (F).obj L.symmetrisation :=
  (symmetricBundleBaseChangeIso (K := K) A L).symm

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] [IsAbelianVariety A] in
private theorem groundSymmetricIso_semilinear (σ : K ≃ₐ[k] K) (L : A.left.Modules)
    (natural : (pb (geometricGaloisSchemeMap A σ)).map
        (symmetricBundleBaseChangeIso (K := K) A L).hom ≫
        (geometricGaloisSymmetricBundleIso A σ L).hom =
      (geometricGaloisSchemeMap_lineBundleIso A σ L.symmetrisation).hom ≫
        (symmetricBundleBaseChangeIso (K := K) A L).hom) :
    (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).map
        (groundSymmetricIso (K := K) L).hom ≫
        (geometricGaloisSchemeMap_lineBundleIso A σ L.symmetrisation).hom =
      (geometricGaloisSymmetricBundleIso A σ L).hom ≫ (groundSymmetricIso (K := K) L).hom :=
  inverse_comm (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ))
    (symmetricBundleBaseChangeIso (K := K) A L) _ _ natural

/-- The canonical symmetrized section on the pullback of the ground-field symmetrization. -/
def groundSymmetricSection (L : A.left.Modules) (s : J →* ThetaGroup J ((F).obj L))
    (hs : Function.RightInverse s (thetaProjection J ((F).obj L))) :
    J →* ThetaGroup J ((F).obj L.symmetrisation) :=
  thetaSectionOfIso J (groundSymmetricIso (K := K) L) (thetaSymmetricSection J ((F).obj L) s hs)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
theorem groundSymmetricSection_rightInverse (L : A.left.Modules)
    (s : J →* ThetaGroup J ((F).obj L))
    (hs : Function.RightInverse s (thetaProjection J ((F).obj L))) :
    Function.RightInverse (groundSymmetricSection i L s hs)
      (thetaProjection J ((F).obj L.symmetrisation)) :=
  thetaSectionOfIso_rightInverse J _ _ (thetaSymmetricSection_rightInverse J ((F).obj L) s hs)

private theorem thetaSymmetricSection_comm (L : A.left.Modules) [L.IsInvertible]
    (s : J →* ThetaGroup J ((F).obj L))
    (hs : Function.RightInverse s (thetaProjection J ((F).obj L))) (σ : K ≃ₐ[k] K) (x : J) :
    (thetaSymmetricSection J ((F).obj L) s hs (geometricKernelGalois i σ x)).val.2.asIso.inv ≫
        semilinearLift (geometricGaloisSchemeMap A σ) (geometricGaloisSymmetricBundleIso A σ L) =
      semilinearLift (geometricGaloisSchemeMap A σ) (geometricGaloisSymmetricBundleIso A σ L) ≫
        (thetaSymmetricSection J ((F).obj L) s hs x).val.2.asIso.inv := by
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  exact thetaSection_comm_of_transport J (geometricGaloisSchemeMap A σ) (geometricKernelGalois i σ)
    (geometricKernelGalois_translate i σ) (thetaSymmetricSection J ((F).obj L) s hs)
    (thetaSymmetricSection_rightInverse J ((F).obj L) s hs)
    (geometricGaloisSymmetricBundleIso A σ L) (geometricThetaSymmetricSection_galois i L s hs σ) x

/-- The symmetrized section commutes with the semilinear Galois maps of the ground bundle. -/
theorem groundSymmetricSection_galois (L : A.left.Modules) [L.IsInvertible]
    (s : J →* ThetaGroup J ((F).obj L))
    (hs : Function.RightInverse s (thetaProjection J ((F).obj L))) (σ : K ≃ₐ[k] K)
    (natural : (pb (geometricGaloisSchemeMap A σ)).map
        (symmetricBundleBaseChangeIso (K := K) A L).hom ≫
        (geometricGaloisSymmetricBundleIso A σ L).hom =
      (geometricGaloisSchemeMap_lineBundleIso A σ L.symmetrisation).hom ≫
        (symmetricBundleBaseChangeIso (K := K) A L).hom)
    (x : J) :
    (groundSymmetricSection i L s hs (geometricKernelGalois i σ x)).val.2.asIso.inv ≫
        semilinearLift (geometricGaloisSchemeMap A σ)
          (geometricGaloisSchemeMap_lineBundleIso A σ L.symmetrisation) =
      semilinearLift (geometricGaloisSchemeMap A σ)
          (geometricGaloisSchemeMap_lineBundleIso A σ L.symmetrisation) ≫
        (groundSymmetricSection i L s hs x).val.2.asIso.inv := by
  have h := thetaSectionOfIso_comm_semilinear J (geometricGaloisSchemeMap A σ)
    (geometricKernelGalois i σ) (thetaSymmetricSection J ((F).obj L) s hs)
    (groundSymmetricIso (K := K) L) _ _ (groundSymmetricIso_semilinear σ L natural)
    (thetaSymmetricSection_comm i L s hs σ) x
  have e : groundSymmetricSection i L s hs = thetaSectionOfIso J (groundSymmetricIso (K := K) L)
    (thetaSymmetricSection J ((F).obj L) s hs) := rfl
  rw [e]
  convert h using 1

variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
local notation "kerₖ" => isPullback_kernelPair_baseChange β i q ker
variable [Etale H.hom]

local instance baseChangeEtale : Etale (Hₖ).hom := by
  change Etale (pullback.snd H.hom β)
  infer_instance

set_option maxHeartbeats 1000000 in
/-- An overlap isomorphism with the chart maps of a Galois-equivariant theta section is
Galois compatible on the canonical scalar model. -/
theorem geometricOverlapCanonicalIso_galois_of_section
    (sq : ChosenPullback q.left q.left) (sq' : ChosenPullback (qₖ).left (qₖ).left)
    (δ : sq'.pullback ⟶ sq.pullback)
    (h₁ : sq'.p₁ ≫ p = δ ≫ sq.p₁) (h₂ : sq'.p₂ ≫ p = δ ≫ sq.p₂)
    (L : A.left.Modules)
    (hδ : IsPullback δ (sq'.p₁ ≫ (Aₖ).hom) (sq.p₁ ≫ A.hom) β)
    (S : J →* ThetaGroup J ((F).obj L)) (hS : Function.RightInverse S (thetaProjection J ((F).obj L)))
    (σ : K ≃ₐ[k] K)
    (comm : ∀ x : J, (S (geometricKernelGalois i σ x)).val.2.asIso.inv ≫
        semilinearLift (geometricGaloisSchemeMap A σ) (geometricGaloisSchemeMap_lineBundleIso A σ L) =
      semilinearLift (geometricGaloisSchemeMap A σ) (geometricGaloisSchemeMap_lineBundleIso A σ L) ≫
        (S x).val.2.asIso.inv)
    (e : (pb sq'.p₁).obj ((F).obj L) ≅ (pb sq'.p₂).obj ((F).obj L))
    (restricts : ∀ h, (pb (chosenTranslationGraph iₖ kerₖ sq' h)).map e.hom =
      thetaChartMap iₖ J ((F).obj L) S hS (kernelPointMap iₖ).rangeRestrict (fun _ => rfl) kerₖ sq' h) :
    let D := Over.mk (sq.p₁ ≫ A.hom)
    let E := geometricOverlapCanonicalIso q.left (qₖ).left p sq sq' A.hom (Aₖ).hom δ h₁ h₂ L hδ e
    (pb (geometricGaloisSchemeMap D σ)).map E.hom ≫
        (geometricGaloisSchemeMap_lineBundleIso D σ ((pb sq.p₂).obj L)).hom =
      (geometricGaloisSchemeMap_lineBundleIso D σ ((pb sq.p₁).obj L)).hom ≫ E.hom := by
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  have hx : sq'.p₁ ≫ (Aₖ).hom = sq'.p₂ ≫ (Aₖ).hom := by
    have w : (qₖ).left ≫ ((Over.pullback β).obj B).hom = (Aₖ).hom := (qₖ).w
    rw [← w, ← Category.assoc, sq'.condition, Category.assoc]
  refine galoisCompatible_of_charts q.left (qₖ).left p sq sq' A.hom (Aₖ).hom δ h₁ h₂ L
    (IsPullback.of_hasPullback A.hom β) hδ hx e σ (geometricGaloisSchemeMap A σ)
    (geometricGaloisSchemeMap_fst A σ) (geometricGaloisSchemeMap_snd A σ)
    (semilinearLift (geometricGaloisSchemeMap A σ) (geometricGaloisSchemeMap_lineBundleIso A σ L))
    (semilinearLift_base _ _) ?_ (chosenTranslationGraph iₖ kerₖ sq')
    (chosenTranslationGraph_covers iₖ kerₖ sq') (chosenTranslationGraph_p₁ iₖ kerₖ sq')
    (kernelPointGalois H σ) (kernelPointGalois_surjective H σ) (fun h => ?_)
    (fun h => (S ((kernelPointMap iₖ).rangeRestrict h)).val.2.asIso.inv) (fun h => ?_)
    (thetaChart_total iₖ J ((F).obj L) S hS _ (fun _ => rfl) kerₖ sq' e.hom restricts)
  · exact (Category.assoc _ _ _).trans
      (modulePullbackLift_compOfEq_inv _ p p (geometricGaloisSchemeMap_fst A σ) L)
  · rw [← Category.assoc, chosenTranslationGraph_p₂, chosenTranslationGraph_p₂]
    exact kernelPointTranslation_galois i σ h
  · rw [← geometricKernelGalois_point]
    exact comm _

set_option maxHeartbeats 1000000 in
/-- The symmetrized theta action supplies the Galois compatibility used in arithmetic descent.
The section is any one whose lifts are those of the canonical symmetrized section, moved to
the pullback of the ground-field symmetrization. -/
theorem geometricOverlapCanonicalIso_galois_of_symmetric
    (sq : ChosenPullback q.left q.left) (sq' : ChosenPullback (qₖ).left (qₖ).left)
    (δ : sq'.pullback ⟶ sq.pullback)
    (h₁ : sq'.p₁ ≫ p = δ ≫ sq.p₁) (h₂ : sq'.p₂ ≫ p = δ ≫ sq.p₂)
    (L : A.left.Modules) [L.IsInvertible]
    (hδ : IsPullback δ (sq'.p₁ ≫ (Aₖ).hom) (sq.p₁ ≫ A.hom) β)
    (s : J →* ThetaGroup J ((F).obj L)) (hs : Function.RightInverse s (thetaProjection J ((F).obj L)))
    (S : J →* ThetaGroup J ((F).obj L.symmetrisation))
    (hS : Function.RightInverse S (thetaProjection J ((F).obj L.symmetrisation)))
    (hSs : S = groundSymmetricSection i L s hs)
    (e : (pb sq'.p₁).obj ((F).obj L.symmetrisation) ≅ (pb sq'.p₂).obj ((F).obj L.symmetrisation))
    (natural : ∀ σ : K ≃ₐ[k] K, (pb (geometricGaloisSchemeMap A σ)).map
        (symmetricBundleBaseChangeIso (K := K) A L).hom ≫
        (geometricGaloisSymmetricBundleIso A σ L).hom =
      (geometricGaloisSchemeMap_lineBundleIso A σ L.symmetrisation).hom ≫
        (symmetricBundleBaseChangeIso (K := K) A L).hom)
    (restricts : ∀ h, (pb (chosenTranslationGraph iₖ kerₖ sq' h)).map e.hom =
      thetaChartMap iₖ J ((F).obj L.symmetrisation) S hS (kernelPointMap iₖ).rangeRestrict
        (fun _ => rfl) kerₖ sq' h) (σ : K ≃ₐ[k] K) :
    let D := Over.mk (sq.p₁ ≫ A.hom)
    let E := geometricOverlapCanonicalIso q.left (qₖ).left p sq sq' A.hom (Aₖ).hom δ h₁ h₂
      L.symmetrisation hδ e
    (pb (geometricGaloisSchemeMap D σ)).map E.hom ≫
        (geometricGaloisSchemeMap_lineBundleIso D σ ((pb sq.p₂).obj L.symmetrisation)).hom =
      (geometricGaloisSchemeMap_lineBundleIso D σ ((pb sq.p₁).obj L.symmetrisation)).hom ≫ E.hom := by
  subst hSs
  exact geometricOverlapCanonicalIso_galois_of_section i ker sq sq' δ h₁ h₂ L.symmetrisation hδ _ hS σ
    (groundSymmetricSection_galois i L s hs σ (natural σ)) e restricts

end
end Fpt.MilneConstant.TateGraph
