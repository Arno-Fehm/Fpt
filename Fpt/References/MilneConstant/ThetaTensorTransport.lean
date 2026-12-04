import Fpt.References.MilneConstant.ThetaInversionTransport
import Fpt.References.MilneConstant.ThetaPullbackSquareTensor

/-! Transporting tensors of theta lifts. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry
open MonoidalCategory Scheme.Modules

universe u
noncomputable section
set_option maxHeartbeats 1500000

variable {X Y : Scheme.{u}}

/-- Tensoring two vertical linearizations transports the tensor of the
compatible module automorphisms. -/
theorem moduleTensorAut_linearization {M N M' N' : X.Modules}
    (e : M ≅ M') (d : N ≅ N') (a : moduleTensorAutDomain M N) :
    let b : moduleTensorAutDomain M' N' :=
      ⟨(moduleIsoAut e a.val.1, moduleIsoAut d a.val.2),
        (moduleIsoAut_inv_base e a.val.1).trans
          (a.property.trans (moduleIsoAut_inv_base d a.val.2).symm)⟩
    moduleIsoAut (e ⊗ᵢ d) (moduleTensorAut M N a) = moduleTensorAut M' N' b := by
  intro b
  apply moduleIsoAut_eq_of_inverse_intertwines
  exact moduleTensorMor_intertwines e.hom d.hom a.val.1.asIso.inv a.val.2.asIso.inv
    b.val.1.asIso.inv b.val.2.asIso.inv a.property b.property
    (moduleIsoAut_inv_base e a.val.1).symm
    (moduleIsoAut_inverse_intertwines e a.val.1) (moduleIsoAut_inverse_intertwines d a.val.2)

/-- The pullback tensorator compares the actual pullback of a tensor
of lifts with the tensor of their pullbacks. -/
theorem modulePullbackAut_tensor (f : X ⟶ Y) {M N : Y.Modules}
    (a : equivariantModuleAut f M) (b : equivariantModuleAut f N)
    (htop : a.val.2.asIso.inv.base = b.val.2.asIso.inv.base)
    (hbottom : a.val.1.asIso.inv = b.val.1.asIso.inv) :
    let F := Scheme.Modules.pullback f
    let μ := Functor.Monoidal.μIso F M N
    let v : moduleTensorAutDomain M N := ⟨(a.val.2, b.val.2), htop⟩
    let pair : equivariantModuleAut f (M ⊗ N) :=
      ⟨(a.val.1, moduleTensorAut M N v),
        (congrArg (f ≫ ·) (moduleTensorAut_inv_base v)).trans a.property⟩
    let pulled : moduleTensorAutDomain (F.obj M) (F.obj N) :=
      ⟨(modulePullbackAut f M a, modulePullbackAut f N b),
        (modulePullbackAut_inv_base f M a).trans
          (hbottom.trans (modulePullbackAut_inv_base f N b).symm)⟩
    moduleIsoAut μ.symm (modulePullbackAut f (M ⊗ N) pair) =
      moduleTensorAut (F.obj M) (F.obj N) pulled := by
  obtain ⟨⟨aBase, aLift⟩, ha⟩ := a
  obtain ⟨⟨bBase, bLift⟩, hb⟩ := b
  have iso : aBase.asIso.symm = bBase.asIso.symm := Iso.ext hbottom
  have eq : aBase = bBase := Aut.ext (congrArg Iso.symm iso)
  subst bBase
  intro F μ v pair pulled
  have forward : moduleIsoAut μ (moduleTensorAut (F.obj M) (F.obj N) pulled) =
      modulePullbackAut f (M ⊗ N) pair := by
    apply moduleIsoAut_eq_of_inverse_intertwines
    exact (modulePullbackMap_moduleTensorMor f aBase.asIso.inv
      aLift.asIso.inv bLift.asIso.inv htop ha hb).symm
  change (moduleIsoAut μ).symm _ = _
  exact ((moduleIsoAut μ).symm_apply_eq).mpr forward.symm

/-- Transport a lift with the tensor linearization by transporting each
factor. The equalities on the module components identify the given lifts
with their tensors. -/
theorem modulePullbackAut_tensor_linearization (f : X ⟶ Y)
    {M N : Y.Modules} {M' N' : X.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ M')
    (d : (Scheme.Modules.pullback f).obj N ≅ N')
    (a : equivariantModuleAut f M) (b : equivariantModuleAut f N)
    (htop : a.val.2.asIso.inv.base = b.val.2.asIso.inv.base)
    (hbottom : a.val.1.asIso.inv = b.val.1.asIso.inv)
    (ab : equivariantModuleAut f (M ⊗ N)) (hbase : ab.val.1 = a.val.1)
    (hlift : ab.val.2 = moduleTensorAut M N ⟨(a.val.2, b.val.2), htop⟩)
    (result : moduleTensorAutDomain M' N')
    (hleft : moduleIsoAut e (modulePullbackAut f M a) = result.val.1)
    (hright : moduleIsoAut d (modulePullbackAut f N b) = result.val.2) :
    moduleIsoAut ((Functor.Monoidal.μIso (Scheme.Modules.pullback f) M N).symm ≪≫ (e ⊗ᵢ d))
      (modulePullbackAut f (M ⊗ N) ab) = moduleTensorAut M' N' result := by
  let F := Scheme.Modules.pullback f
  let tensorator := Functor.Monoidal.μIso F M N
  let v : moduleTensorAutDomain M N := ⟨(a.val.2, b.val.2), htop⟩
  let tensorLift : equivariantModuleAut f (M ⊗ N) :=
    ⟨(a.val.1, moduleTensorAut M N v),
      (congrArg (f ≫ ·) (moduleTensorAut_inv_base v)).trans a.property⟩
  have hlifts : ab = tensorLift := Subtype.ext (Prod.ext hbase hlift)
  let pulled : moduleTensorAutDomain (F.obj M) (F.obj N) :=
    ⟨(modulePullbackAut f M a, modulePullbackAut f N b),
      (modulePullbackAut_inv_base f M a).trans
        (hbottom.trans (modulePullbackAut_inv_base f N b).symm)⟩
  let transported : moduleTensorAutDomain M' N' :=
    ⟨(moduleIsoAut e pulled.val.1, moduleIsoAut d pulled.val.2),
      (moduleIsoAut_inv_base e pulled.val.1).trans
        (pulled.property.trans (moduleIsoAut_inv_base d pulled.val.2).symm)⟩
  have htensor : moduleIsoAut tensorator.symm (modulePullbackAut f (M ⊗ N) tensorLift) =
      moduleTensorAut (F.obj M) (F.obj N) pulled :=
    modulePullbackAut_tensor f a b htop hbottom
  calc
    _ = moduleIsoAut (e ⊗ᵢ d)
        (moduleIsoAut tensorator.symm (modulePullbackAut f (M ⊗ N) ab)) :=
      moduleIsoAut_trans tensorator.symm (e ⊗ᵢ d) _
    _ = moduleIsoAut (e ⊗ᵢ d) (moduleTensorAut (F.obj M) (F.obj N) pulled) :=
      congrArg (moduleIsoAut (e ⊗ᵢ d))
        ((congrArg (fun z => moduleIsoAut tensorator.symm (modulePullbackAut f (M ⊗ N) z))
          hlifts).trans htensor)
    _ = moduleTensorAut M' N' transported := moduleTensorAut_linearization e d pulled
    _ = _ := congrArg (moduleTensorAut M' N') (Subtype.ext (Prod.ext hleft hright))

end
end Fpt.MilneConstant
