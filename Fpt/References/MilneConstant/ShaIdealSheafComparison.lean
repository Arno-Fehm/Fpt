import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module

/-! The kernel and subsheaf descriptions of the ideal of a closed subscheme
agree on every open, including nonaffine opens. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {X : Scheme.{u}} (J : X.IdealSheafData)

private theorem toModulesι_mem_sections (U : X.Opensᵒᵖ) (s : Γ(J.toModules,U.unop)) :
    J.toModulesι.val.app U s ∈ J.submodule.toSubmodule.obj U := by
  have h := J.range_toModulesι_app_eq_idealOfOpens U.unop
  exact h.subset ⟨s,rfl⟩

def idealSheafComparison : J.toModules ≅ J.sheaf := by
  let f : J.toModules ⟶ J.sheaf := TauCeti.SheafOfModules.liftToSubmodule J.submodule
    J.toModulesι (toModulesι_mem_sections J)
  have hf : IsIso f := TauCeti.SheafOfModules.isIso_liftToSubmodule _ _ _
    (fun U => J.injective_toModulesι_app U.unop)
    (fun U s h => (J.range_toModulesι_app_eq_idealOfOpens U.unop).symm.subset h)
  exact @asIso _ _ _ _ f hf

end
end Fpt.MilneConstant.ShaTate
