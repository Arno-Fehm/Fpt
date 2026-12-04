import Fpt.References.MilneConstant.TateThetaScalarTransport
import Fpt.References.MilneConstant.TateThetaIso

/-! Theta commutators multiply under tensor products of invertible modules. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped commutatorElement
universe u
noncomputable section
variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) (L M : A.left.Modules)

private def thetaTensorFactors (a : ThetaGroup H L) (b : ThetaGroup H M)
    (h : thetaProjection H L a = thetaProjection H M b) : moduleTensorAutDomain L M :=
  ⟨(a.val.2,b.val.2), a.property.trans
    ((congrArg (fun x : H => (translateSection x.val).left) h).trans b.property.symm)⟩

/-- Tensor two lifts of the same translation to produce a lift on the tensor product. -/
def thetaTensorLift (a : ThetaGroup H L) (b : ThetaGroup H M)
    (h : thetaProjection H L a = thetaProjection H M b) : ThetaGroup H (L ⊗ M) :=
  ⟨(thetaProjection H L a, moduleTensorAut L M (thetaTensorFactors H L M a b h)),
    (moduleTensorAut_inv_base (thetaTensorFactors H L M a b h)).trans a.property⟩

theorem thetaTensorLift_commutator [L.IsInvertible] [M.IsInvertible]
    (a a' : ThetaGroup H L) (b b' : ThetaGroup H M)
    (h : thetaProjection H L a = thetaProjection H M b)
    (h' : thetaProjection H L a' = thetaProjection H M b') :
    thetaCommutator H (L ⊗ M) (thetaTensorLift H L M a b h) (thetaTensorLift H L M a' b' h') =
      thetaCommutator H L a a' * thetaCommutator H M b b' := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  apply moduleFieldScalar_vertical_injective H (L ⊗ M)
  dsimp only
  rw [← thetaCommutator_moduleAut]
  exact moduleTensorAut_commutator_fieldScalar L M
    (thetaTensorFactors H L M a b h) (thetaTensorFactors H L M a' b' h') _ _
    (thetaCommutator_moduleAut H L a a') (thetaCommutator_moduleAut H M b b')

/-- Changing the line bundle by an isomorphism leaves the projected translation fixed. -/
def thetaIsoLift (e : L ≅ M) (a : ThetaGroup H L) : ThetaGroup H M :=
  ⟨(thetaProjection H L a, moduleIsoAut e a.val.2),
    (moduleIsoAut_inv_base e a.val.2).trans a.property⟩

theorem thetaIsoLift_commutator [L.IsInvertible] [M.IsInvertible]
    (e : L ≅ M) (a b : ThetaGroup H L) :
    thetaCommutator H M (thetaIsoLift H L M e a) (thetaIsoLift H L M e b) =
      thetaCommutator H L a b := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  apply moduleFieldScalar_vertical_injective H M
  dsimp only
  rw [← thetaCommutator_moduleAut]
  exact (map_commutatorElement (moduleIsoAut e) a.val.2 b.val.2).symm.trans
    ((congrArg (moduleIsoAut e) (thetaCommutator_moduleAut H L a b)).trans
      (moduleIsoAut_fieldScalar e _))

/-- The finite-level theta pairing of a tensor product is the product
of the pairings, on any subgroup killed by the given exponent. -/
theorem thetaPairing_tensor [L.IsInvertible] [M.IsInvertible] (m : ℕ)
    (kill : ∀ x : H, x.val ^ m = 1) (x y : H) :
    thetaPairing H (L ⊗ M) m kill x y =
      thetaPairing H L m kill x y * thetaPairing H M m kill x y := by
  let e := (L.tensorPowTensorObjIso M m).symm
  obtain ⟨a, ha⟩ := thetaProjection_surjective H L m kill x
  obtain ⟨b, hb⟩ := thetaProjection_surjective H M m kill x
  obtain ⟨a', ha'⟩ := thetaProjection_surjective H L m kill y
  obtain ⟨b', hb'⟩ := thetaProjection_surjective H M m kill y
  let t := thetaTensorLift H _ _ a b (ha.trans hb.symm)
  let t' := thetaTensorLift H _ _ a' b' (ha'.trans hb'.symm)
  let z := thetaIsoLift H _ _ e t
  let z' := thetaIsoLift H _ _ e t'
  have hz : thetaProjection H _ z = x := ha
  have hz' : thetaProjection H _ z' = y := ha'
  calc
    _ = thetaCommutator H _ z z' := hz ▸ hz' ▸ thetaPairing_projection H (L ⊗ M) m kill z z'
    _ = thetaCommutator H _ t t' := thetaIsoLift_commutator H _ _ e t t'
    _ = _ := by
      rw [thetaTensorLift_commutator H _ _ a a' b b',
        ← thetaPairing_projection H L m kill a a', ← thetaPairing_projection H M m kill b b',
        ha, ha', hb, hb']
end
end Fpt.MilneConstant
