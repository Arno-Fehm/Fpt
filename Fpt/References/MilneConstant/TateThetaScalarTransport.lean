import Fpt.References.MilneConstant.TateThetaPullbackAut
import Fpt.References.MilneConstant.TateThetaTensor
import Fpt.References.MilneConstant.TateThetaScalarActions
import WeilConjectures.AlgebraicGeometry.Cohomology.PushforwardZero
import WeilConjectures.AlgebraicGeometry.PullbackTensorUnitSection
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal

/-! Scalar actions under pullback and tensor product of lifts. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory Scheme.Modules
open scoped commutatorElement

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem tensor_smulHom {X : Scheme.{u}} {M N : X.Modules} (c d : Γ(X, ⊤)) :
    (M.smulHom c ⊗ₘ N.smulHom d) = (M ⊗ N).smulHom (c * d) := by
  let := presheafMonoidalCategory X
  let : MonoidalCategory (SheafOfModules X.ringCatSheaf) :=
    inferInstanceAs (MonoidalCategory X.Modules)
  apply (cancel_epi (SheafOfModules.tensorObjIsoSheafification M N).inv).mp
  apply ((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).homEquiv (M.val ⊗ N.val) (M ⊗ N)).injective
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro s t
  change (M.smulHom c ⊗ₘ N.smulHom d).app U.unop (tmulSection s t) =
    ((M ⊗ N).smulHom (c * d)).app U.unop (tmulSection s t)
  rw [tensorHom_app_tmulSection, smulHom_app_apply, smulHom_app_apply, smulHom_app_apply,
    smul_tmulSection, tmulSection_smul, smul_smul, map_mul]

variable {k : Type u} [Field k]
variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
variable (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
variable (L : Y.Modules) [L.IsInvertible]

/-- Pullback over the field preserves the action of its scalars on a line bundle. -/
theorem pullback_mapAut_fieldScalar (c : kˣ) :
    (Scheme.Modules.pullback f).mapAut L (moduleFieldScalar L c) =
      moduleFieldScalar ((Scheme.Modules.pullback f).obj L) c := by
  apply Aut.ext
  apply Iso.ext
  change (Scheme.Modules.pullback f).map (moduleFieldScalar L c).asIso.hom =
    (moduleFieldScalar ((Scheme.Modules.pullback f).obj L) c).asIso.hom
  rw [moduleFieldScalar_hom, moduleFieldScalar_hom, pullback_map_smulHom,
    Scheme.Hom.appTop_globalSectionsRingHom]

/-- Pullback carries a scalar commutator of two compatible lifts to the same scalar. -/
theorem modulePullbackAut_commutator_fieldScalar (a b : equivariantModuleAut f L)
    (hbase : Commute a.val.1 b.val.1) (c : kˣ)
    (hscalar : ⁅a.val.2, b.val.2⁆ = (moduleAt Y).mapAut L (moduleFieldScalar L c)) :
    ⁅modulePullbackAut f L a, modulePullbackAut f L b⁆ =
      (moduleAt X).mapAut _ (moduleFieldScalar ((Scheme.Modules.pullback f).obj L) c) := by
  have h : ⁅a, b⁆ = modulePullbackVerticalAut f L (moduleFieldScalar L c) := by
    apply Subtype.ext
    exact Prod.ext hbase.commutator_eq hscalar
  rw [← map_commutatorElement, h, modulePullbackAut_vertical, pullback_mapAut_fieldScalar]

variable (M N : X.Modules) [M.IsInvertible] [N.IsInvertible]

/-- Tensoring vertical field-scalar actions multiplies the scalars. -/
theorem moduleTensorAut_fieldScalar (c d : kˣ) :
    moduleTensorAut M N
      ⟨((moduleAt X).mapAut M (moduleFieldScalar M c),
        (moduleAt X).mapAut N (moduleFieldScalar N d)), rfl⟩ =
      (moduleAt X).mapAut (M ⊗ N) (moduleFieldScalar (M ⊗ N) (c * d)) := by
  apply Aut.ext
  apply Iso.ext
  change moduleTensorMor ((moduleAt X).map (moduleFieldScalar M c).asIso.hom)
      ((moduleAt X).map (moduleFieldScalar N d).asIso.hom) rfl =
    (moduleAt X).map (moduleFieldScalar (M ⊗ N) (c * d)).asIso.hom
  rw [moduleTensorMor_vertical, moduleFieldScalar_hom, moduleFieldScalar_hom,
    moduleFieldScalar_hom, tensor_smulHom, Units.val_mul, map_mul]

/-- Tensoring compatible lifts multiplies their two scalar commutators. -/
theorem moduleTensorAut_commutator_fieldScalar (a b : moduleTensorAutDomain M N)
    (c d : kˣ)
    (hc : ⁅a.val.1, b.val.1⁆ = (moduleAt X).mapAut M (moduleFieldScalar M c))
    (hd : ⁅a.val.2, b.val.2⁆ = (moduleAt X).mapAut N (moduleFieldScalar N d)) :
    ⁅moduleTensorAut M N a, moduleTensorAut M N b⁆ =
      (moduleAt X).mapAut (M ⊗ N) (moduleFieldScalar (M ⊗ N) (c * d)) := by
  have h : ⁅a, b⁆ =
      (⟨((moduleAt X).mapAut M (moduleFieldScalar M c),
        (moduleAt X).mapAut N (moduleFieldScalar N d)), rfl⟩ : moduleTensorAutDomain M N) :=
    Subtype.ext (Prod.ext hc hd)
  rw [← map_commutatorElement, h, moduleTensorAut_fieldScalar]

end
end Fpt.MilneConstant
