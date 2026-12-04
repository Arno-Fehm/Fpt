import Fpt.References.MilneConstant.ThetaSectionTransport
import Fpt.References.MilneConstant.ThetaSymmetricSection
import Fpt.References.MilneConstant.ThetaInversionTransport

/-! Inversion and transport of the two factors of the symmetric theta bundle. -/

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
local notation "T" => thetaTranslationAut A

/-- The inverse factor of the symmetrized action paired with the
transported base translation. -/
def thetaInverseTransportPair (x : H) : equivariantModuleAut f N := by
  let a : equivariantModuleAut i L := thetaInversePair H L s hs x
  let u : Aut (moduleOverScheme N) := modulePullbackAut i L a
  refine ⟨(thetaTranslationAut A (α x).val, u), ?_⟩
  change f ≫ u.asIso.inv.base = (translateSection (α x).val).left ≫ f
  have base : u.asIso.inv.base = (translateSection x.val).left :=
    modulePullbackAut_inv_base i L a
  exact (congrArg (f ≫ ·) base).trans (hf x).symm

variable (w : f ≫ (ι[A]).left = (ι[A]).left ≫ f)
variable (e : (Scheme.Modules.pullback f).obj L ≅ L)

/-- Transport the inverse factor given the transport law at the inverse point. -/
theorem thetaInverseFactor_transport_of_lift (x : H)
    (t : H →* ThetaGroup H L) (ht : Function.RightInverse t (thetaProjection H L))
    (transported : (t (α x⁻¹)).val.2 = moduleIsoAut e
      (modulePullbackAut f L (thetaSectionEquivariantPair H f α hf s hs x⁻¹))) :
    moduleIsoAut (inversePullbackLinearization f i w e)
      (modulePullbackAut f N (thetaInverseTransportPair H L f α hf s hs x)) =
    modulePullbackAut i L (thetaInversePair H L t ht (α x)) := by
  let v := (s x⁻¹).val.2
  let b := T x.val
  let c := T (α x⁻¹).val
  let a := T (α x).val
  let cf := thetaSectionEquivariantPair H f α hf s hs x⁻¹
  have hi : i ≫ v.asIso.inv.base = b.asIso.inv ≫ i :=
    (thetaInversePair H L s hs x).property
  have hfc : f ≫ v.asIso.inv.base = c.asIso.inv ≫ f := cf.property
  have hfb : f ≫ b.asIso.inv = a.asIso.inv ≫ f := (hf x).symm
  have hic : i ≫ c.asIso.inv = a.asIso.inv ≫ i := by
    have tbase : (T (α x⁻¹).val).asIso.inv = (translateSection ((α x)⁻¹ : H).val).left :=
      congrArg (fun y : H => (translateSection y.val).left) (map_inv α x)
    have sbase := thetaSection_lift_base H L s hs (α x)⁻¹
    exact (congrArg (i ≫ ·) (tbase.trans sbase.symm)).trans
      (thetaInversePair H L s hs (α x)).property
  let bi : equivariantModuleAut i L := ⟨(b, v), hi⟩
  let cf' : equivariantModuleAut f L := ⟨(c, v), hfc⟩
  let af : equivariantModuleAut f N := ⟨(a, modulePullbackAut i L bi),
    (congrArg (f ≫ ·) (modulePullbackAut_inv_base i L bi)).trans hfb⟩
  let ai : equivariantModuleAut i L :=
    ⟨(a, moduleIsoAut e (modulePullbackAut f L cf')),
      (congrArg (i ≫ ·) ((moduleIsoAut_inv_base e _).trans
        (modulePullbackAut_inv_base f L cf'))).trans hic⟩
  have step : moduleIsoAut (inversePullbackLinearization f i w e)
      (modulePullbackAut f N af) =
      modulePullbackAut i L ai :=
    modulePullbackAut_inverse_linearization f i w L e v a b c hi hfc hfb hic
  have hbi : bi = thetaInversePair H L s hs x := Subtype.ext rfl
  have haf : thetaInverseTransportPair H L f α hf s hs x = af :=
    Subtype.ext (Prod.ext rfl (congrArg (modulePullbackAut i L) hbi.symm))
  have hcf : cf' = cf := Subtype.ext rfl
  have hv : (t (α x)⁻¹).val.2 = moduleIsoAut e (modulePullbackAut f L cf) :=
    (congrArg (fun y : H => (t y).val.2) (map_inv α x).symm).trans transported
  have ha : ai = thetaInversePair H L t ht (α x) := by
    apply Subtype.ext
    exact Prod.ext rfl ((congrArg (fun z => moduleIsoAut e (modulePullbackAut f L z)) hcf).trans
      hv.symm)
  exact (congrArg (fun z => moduleIsoAut (inversePullbackLinearization f i w e)
    (modulePullbackAut f N z)) haf).trans (step.trans (congrArg (modulePullbackAut i L) ha))

/-- The actual inverse factor in the canonical symmetrized section
transports to the inverse factor of the transported original section. -/
theorem thetaInverseFactor_transport (x : H) :
    let t := thetaTransportSection H f α hf s hs e
    let ht := thetaTransportSection_rightInverse H f α hf s hs e
    moduleIsoAut (inversePullbackLinearization f i w e)
      (modulePullbackAut f N (thetaInverseTransportPair H L f α hf s hs x)) =
    modulePullbackAut i L (thetaInversePair H L t ht (α x)) :=
  thetaInverseFactor_transport_of_lift H L f α hf s hs w e x _ _
    (thetaTransportSection_moduleAut H f α hf s hs e x⁻¹)

/-- The linearization on the tensor with the inverse pullback. -/
def thetaSymmetricLinearization (commutes : f ≫ (ι[A]).left = (ι[A]).left ≫ f)
    (linearization : (Scheme.Modules.pullback f).obj L ≅ L) :
    (Scheme.Modules.pullback f).obj (L ⊗ N) ≅ L ⊗ N :=
  (Functor.Monoidal.μIso (Scheme.Modules.pullback f) L N).symm ≪≫
    (linearization ⊗ᵢ inversePullbackLinearization f i commutes linearization)

end
end Fpt.MilneConstant
