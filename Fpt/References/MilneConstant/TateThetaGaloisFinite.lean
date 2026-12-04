import Fpt.References.MilneConstant.TateThetaGaloisModel
import Fpt.References.MilneConstant.TateThetaSemilinear
import Fpt.References.MilneConstant.TateThetaTranslationAut
import Fpt.References.MilneConstant.TateThetaIso

/-! Galois covariance of the finite theta commutators of a descended line bundle. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped commutatorElement

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "P" => (𝟙_ (Over (Spec (.of K))) ⟶ Aₖ)

/-- The Galois action on rational sections of the geometric base change. -/
def geometricSectionsGalois (σ : K ≃ₐ[k] K) : P →* P :=
  let e := geometricSections (K := K) A
  (e.toAddMonoidHom.comp ((pointAction A σ).comp e.symm.toAddMonoidHom)).toMultiplicative

/-- The Galois action preserves each finite torsion subgroup of the sections. -/
def thetaTorsionGalois (σ : K ≃ₐ[k] K) (m : ℕ) : thetaTorsion Aₖ m →* thetaTorsion Aₖ m :=
  ((geometricSectionsGalois A σ).comp (thetaTorsion Aₖ m).subtype).codRestrict
    (thetaTorsion Aₖ m) fun x => by
      change (geometricSectionsGalois A σ x.val)^m = 1
      have hx : x.val ^ m = 1 := x.property
      rw [← map_pow, hx, map_one]

private theorem galois_translate_section (σ : K ≃ₐ[k] K) (x : P) :
    (translateSection (geometricSectionsGalois A σ x)).left ≫ geometricGaloisSchemeMap A σ =
      geometricGaloisSchemeMap A σ ≫ (translateSection x).left := by
  let e := geometricSections (K := K) A
  let y := e.symm (Additive.ofMul x)
  have hy : (e y).toMul = x := congrArg Additive.toMul (e.apply_symm_apply _)
  change (translateSection (e (pointAction A σ y)).toMul).left ≫ geometricGaloisSchemeMap A σ =
    geometricGaloisSchemeMap A σ ≫ (translateSection x).left
  rw [← hy]
  exact geometricGaloisSchemeMap_translate A σ y

private def moduleTensorPowCongr {X : Scheme.{u}} {E F : X.Modules} (e : E ≅ F) :
    ∀ m : ℕ, E.tensorPow m ≅ F.tensorPow m
  | 0 => Iso.refl _
  | m + 1 => e ⊗ᵢ moduleTensorPowCongr e m

variable (L : A.left.Modules) [Scheme.Modules.IsInvertible L] (m : ℕ) (σ : K ≃ₐ[k] K)
local notation "M" => (Scheme.Modules.pullback (pullback.fst A.hom β)).obj L
local notation "N" => (M).tensorPow m
local notation "H" => thetaTorsion Aₖ m
local notation "f" => geometricGaloisSchemeMap A σ

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem levelKilled (x : H) : x.val ^ m = 1 := x.property

private def thetaGaloisPair (a : ThetaGroup H N) : equivariantModuleAut f N :=
  ⟨(thetaTranslationAut Aₖ
    (geometricSectionsGalois A σ (thetaProjection H N a).val), a.val.2), by
    change f ≫ a.val.2.asIso.inv.base =
      (translateSection (geometricSectionsGalois A σ (thetaProjection H N a).val)).left ≫ f
    have h : a.val.2.asIso.inv.base = (translateSection (thetaProjection H N a).val).left :=
      a.property
    rw [h, galois_translate_section]⟩

private def thetaGaloisLift (a : ThetaGroup H N)
    (e : (Scheme.Modules.pullback f).obj N ≅ N) : ThetaGroup H N :=
  ⟨(thetaTorsionGalois A σ m (thetaProjection H N a),
    moduleIsoAut e (modulePullbackAut f N (thetaGaloisPair A L m σ a))), by
    change (moduleIsoAut e (modulePullbackAut f N (thetaGaloisPair A L m σ a))).asIso.inv.base =
      (translateSection (thetaTorsionGalois A σ m (thetaProjection H N a)).val).left
    rw [moduleIsoAut_inv_base, modulePullbackAut_inv_base]
    rfl⟩

set_option maxHeartbeats 1000000 in
private theorem thetaGaloisLift_commutator (a b : ThetaGroup H N)
    (e : (Scheme.Modules.pullback f).obj N ≅ N) :
    thetaCommutator H N (thetaGaloisLift A L m σ a e) (thetaGaloisLift A L m σ b e) =
      Units.map σ.toRingHom.toMonoidHom (thetaCommutator H N a b) := by
  let : (Aₖ).left.Over (Spec (.of K)) := ⟨(Aₖ).hom⟩
  let a' := thetaGaloisPair A L m σ a
  let b' := thetaGaloisPair A L m σ b
  let S := modulePullbackAut f N
  let c := thetaCommutator H N a b
  let d := Units.map σ.toRingHom.toMonoidHom c
  have hs : Commute a'.val.1 b'.val.1 :=
    (Commute.all (geometricSectionsGalois A σ (thetaProjection H N a).val)
      (geometricSectionsGalois A σ (thetaProjection H N b).val)).map (thetaTranslationAut Aₖ)
  have hc : ⁅S a', S b'⁆ =
      (moduleAt (Aₖ).left).mapAut _ (moduleFieldScalar ((Scheme.Modules.pullback f).obj N) d) :=
    modulePullbackAut_commutator_semilinear f σ.toRingHom N (geometricGaloisSchemeMap_snd A σ)
      a' b' hs c (thetaCommutator_moduleAut H N a b)
  apply moduleFieldScalar_vertical_injective H N
  dsimp only
  rw [← thetaCommutator_moduleAut H N (thetaGaloisLift A L m σ a e) (thetaGaloisLift A L m σ b e)]
  change ⁅moduleIsoAut e (S a'), moduleIsoAut e (S b')⁆ = _
  exact (map_commutatorElement (moduleIsoAut e) (S a') (S b')).symm.trans
    ((congrArg (moduleIsoAut e) hc).trans (moduleIsoAut_fieldScalar e d))

/-- A line bundle defined over the ground field has a Galois-equivariant finite theta pairing. -/
theorem thetaPairing_galois (x y : H) :
    thetaPairing H M m (levelKilled A m) (thetaTorsionGalois A σ m x)
      (thetaTorsionGalois A σ m y) =
    Units.map σ.toRingHom.toMonoidHom (thetaPairing H M m (levelKilled A m) x y) := by
  obtain ⟨e⟩ := nonempty_pullback_tensorPow_iso f M m
  let E := e ≪≫ moduleTensorPowCongr (geometricGaloisSchemeMap_lineBundleIso A σ L) m
  obtain ⟨a, rfl⟩ := thetaProjection_surjective H M m (levelKilled A m) x
  obtain ⟨b, rfl⟩ := thetaProjection_surjective H M m (levelKilled A m) y
  exact (thetaPairing_projection H M m (levelKilled A m) (thetaGaloisLift A L m σ a E)
    (thetaGaloisLift A L m σ b E)).trans
      ((thetaGaloisLift_commutator A L m σ a b E).trans
        (congrArg (Units.map σ.toRingHom.toMonoidHom)
          (thetaPairing_projection H M m (levelKilled A m) a b).symm))

end
end Fpt.MilneConstant.TateGraph
