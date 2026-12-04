import Fpt.References.MilneConstant.ThetaSymmetricSectionInverse
import Fpt.References.MilneConstant.ThetaTensorTransport

/-! Transport and invariance of the canonical symmetrized theta action. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) (L : A.left.Modules)
variable (f : A.left ⟶ A.left) (α : H ≃* H)
variable (hf : ∀ x : H,
  (translateSection (α x).val).left ≫ f = f ≫ (translateSection x.val).left)
variable (s : H →* ThetaGroup H L) (hs : Function.RightInverse s (thetaProjection H L))

local notation "i" => ι[A].left
local notation "N" => overPullback ι[A] L

variable (w : f ≫ (ι[A]).left = (ι[A]).left ≫ f)
variable (e : (Scheme.Modules.pullback f).obj L ≅ L)

private theorem thetaTransportFactors_sameBase (x : H) :
    (thetaSectionEquivariantPair H f α hf s hs x).val.1.asIso.inv =
      (thetaInverseTransportPair H L f α hf s hs x).val.1.asIso.inv :=
  rfl

private theorem thetaTransportFactors_compatible (x : H) :
    (thetaSectionEquivariantPair H f α hf s hs x).val.2.asIso.inv.base =
      (thetaInverseTransportPair H L f α hf s hs x).val.2.asIso.inv.base :=
  (thetaSymmetricFactors H L s hs x).property

private theorem thetaTransportFactors_eq (x : H) :
    thetaSymmetricFactors H L s hs x =
      ⟨((thetaSectionEquivariantPair H f α hf s hs x).val.2,
        (thetaInverseTransportPair H L f α hf s hs x).val.2),
        thetaTransportFactors_compatible H L f α hf s hs x⟩ :=
  Subtype.ext rfl

omit [IsAbelianVariety A] in
private theorem thetaTransportSection_base (x : H) :
    (thetaSectionEquivariantPair H f α hf s hs x).val.1 =
      thetaTranslationAut A (α x).val :=
  rfl

private theorem thetaSymmetricSection_transport_tensor (x : H)
    (ab : equivariantModuleAut f (L ⊗ N))
    (abBase : ab.val.1 = thetaTranslationAut A (α x).val)
    (abModule : ab.val.2 = moduleTensorAut L N (thetaSymmetricFactors H L s hs x))
    (result : moduleTensorAutDomain L N)
    (left : moduleIsoAut e (modulePullbackAut f L
      (thetaSectionEquivariantPair H f α hf s hs x)) = result.val.1)
    (right : moduleIsoAut (inversePullbackLinearization f i w e) (modulePullbackAut f N
      (thetaInverseTransportPair H L f α hf s hs x)) = result.val.2) :
    moduleIsoAut (thetaSymmetricLinearization L f w e) (modulePullbackAut f (L ⊗ N) ab) =
      moduleTensorAut L N result := by
  let eI := inversePullbackLinearization f i w e
  let a := thetaSectionEquivariantPair H f α hf s hs x
  let b := thetaInverseTransportPair H L f α hf s hs x
  have top := thetaTransportFactors_compatible H L f α hf s hs x
  have bottom := thetaTransportFactors_sameBase H L f α hf s hs x
  have factors := thetaTransportFactors_eq H L f α hf s hs x
  have base : ab.val.1 = a.val.1 :=
    abBase.trans (thetaTransportSection_base H L f α hf s hs x).symm
  exact modulePullbackAut_tensor_linearization f e eI a b top bottom ab base
    (abModule.trans (congrArg (moduleTensorAut L N) factors)) result left right

private theorem thetaSymmetricSection_transport_moduleAut (x : H) :
    let t := thetaTransportSection H f α hf s hs e
    let ht := thetaTransportSection_rightInverse H f α hf s hs e
    let S := thetaSymmetricSection H L s hs
    let hS := thetaSymmetricSection_rightInverse H L s hs
    (thetaTransportSection H f α hf S hS (thetaSymmetricLinearization L f w e) (α x)).val.2 =
      (thetaSymmetricSection H L t ht (α x)).val.2 := by
  intro t ht S hS
  exact (thetaTransportSection_moduleAut H f α hf S hS
      (thetaSymmetricLinearization L f w e) x).trans
    ((thetaSymmetricSection_transport_tensor H L f α hf s hs w e x
      (thetaSectionEquivariantPair H f α hf S hS x) (thetaTransportSection_base H _ f α hf S hS x)
      (thetaSymmetricSection_moduleAut H L s hs x) (thetaSymmetricFactors H L t ht (α x))
      (thetaTransportSection_moduleAut H f α hf s hs e x).symm
      (thetaInverseFactor_transport H L f α hf s hs w e x)).trans
        (thetaSymmetricSection_moduleAut H L t ht (α x)).symm)

/-- Transport the actual canonical symmetrized section. It equals the
symmetrization of the transported original section. -/
theorem thetaSymmetricSection_transport :
    let t := thetaTransportSection H f α hf s hs e
    let ht := thetaTransportSection_rightInverse H f α hf s hs e
    let S := thetaSymmetricSection H L s hs
    let hS := thetaSymmetricSection_rightInverse H L s hs
    thetaTransportSection H f α hf S hS (thetaSymmetricLinearization L f w e) =
      thetaSymmetricSection H L t ht := by
  intro t ht S hS
  apply MonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := α.surjective y
  apply Subtype.ext
  exact Prod.ext ((thetaTransportSection_rightInverse H f α hf S hS
    (thetaSymmetricLinearization L f w e) (α x)).trans
      (thetaSymmetricSection_rightInverse H L t ht (α x)).symm)
    (thetaSymmetricSection_transport_moduleAut H L f α hf s hs w e x)

variable [L.IsInvertible]

/-- The canonical symmetrized section is invariant under transport
by any linearized map commuting with inversion and preserving the subgroup. -/
theorem thetaSymmetricSection_transport_eq :
    let S := thetaSymmetricSection H L s hs
    let hS := thetaSymmetricSection_rightInverse H L s hs
    thetaTransportSection H f α hf S hS (thetaSymmetricLinearization L f w e) = S :=
  (thetaSymmetricSection_transport H L f α hf s hs w e).trans
    (thetaSymmetricSection_unique H L _ _ s hs)

end
end Fpt.MilneConstant
