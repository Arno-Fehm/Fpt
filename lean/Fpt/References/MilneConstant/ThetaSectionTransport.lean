import Fpt.References.MilneConstant.TateThetaIso
import Fpt.References.MilneConstant.TateThetaPullbackAut
import Fpt.References.MilneConstant.TateThetaTranslationAut

/-! Transporting a theta section along an equivariant pullback. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules

universe u
noncomputable section
set_option maxHeartbeats 1500000

section Transport

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) {L M : A.left.Modules}
variable (f : A.left ⟶ A.left) (α : H ≃* H)
variable (hf : ∀ x : H,
  (translateSection (α x).val).left ≫ f = f ≫ (translateSection x.val).left)
variable (s : H →* ThetaGroup H L) (hs : Function.RightInverse s (thetaProjection H L))

/-- A theta lift and the corresponding translation on the source form
an equivariant pair over the specified map of schemes. -/
def thetaSectionEquivariantPair : H →* equivariantModuleAut f L :=
  let base := (thetaTranslationAut A).comp (H.subtype.comp α.toMonoidHom)
  let action := ((MonoidHom.snd H (Aut (moduleOverScheme L))).comp (thetaSubgroup H L).subtype).comp s
  (base.prod action).codRestrict _ fun x => by
    change f ≫ (s x).val.2.asIso.inv.base = (translateSection (α x).val).left ≫ f
    rw [thetaSection_lift_base H L s hs]
    exact (hf x).symm

variable (e : (Scheme.Modules.pullback f).obj L ≅ M)

private def thetaTransportAction : H →* Aut (moduleOverScheme M) :=
  (moduleIsoAut e).toMonoidHom.comp ((modulePullbackAut f L).comp
    ((thetaSectionEquivariantPair H f α hf s hs).comp α.symm.toMonoidHom))

private theorem thetaTransportAction_base (x : H) :
    (thetaTransportAction H f α hf s hs e x).asIso.inv.base = (translateSection x.val).left := by
  change (moduleIsoAut e (modulePullbackAut f L
    (thetaSectionEquivariantPair H f α hf s hs (α.symm x)))).asIso.inv.base = _
  rw [moduleIsoAut_inv_base, modulePullbackAut_inv_base]
  change (translateSection (α (α.symm x)).val).left = _
  exact congrArg (fun y : H => (translateSection y.val).left) (α.apply_symm_apply x)

/-- A pullback linearization transports a splitting, reindexed by the
inverse of the induced automorphism of the subgroup. -/
def thetaTransportSection : H →* ThetaGroup H M :=
  ((MonoidHom.id H).prod (thetaTransportAction H f α hf s hs e)).codRestrict _
    (thetaTransportAction_base H f α hf s hs e)

theorem thetaTransportSection_rightInverse :
    Function.RightInverse (thetaTransportSection H f α hf s hs e) (thetaProjection H M) :=
  fun _ => rfl

/-- At the transported point, the new lift is the linearized pullback
of the old lift over the compatible translation. -/
theorem thetaTransportSection_moduleAut (x : H) :
    (thetaTransportSection H f α hf s hs e (α x)).val.2 =
      moduleIsoAut e (modulePullbackAut f L (thetaSectionEquivariantPair H f α hf s hs x)) := by
  change moduleIsoAut e (modulePullbackAut f L
    (thetaSectionEquivariantPair H f α hf s hs (α.symm (α x)))) = _
  rw [α.symm_apply_apply]

end Transport

end
end Fpt.MilneConstant
