import Nyll.AlgebraicCurves.Models.FunctionFields.FunctionFieldAutomorphisms
import WeilConjectures.Mathlib.AlgebraicGeometry.OrderOfVanishing

/-! The two stalk constructions of the action of a scheme isomorphism
on its function field agree, including for a semilinear isomorphism. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicCurve
noncomputable section
variable {k D : Type} [Field k] [Field D] [Algebra k D] (M : CurveModel k D)

theorem model_functionFieldIso (γ : M.C ≅ M.C) (x : D) :
    M.ffEquiv (M.functionFieldAut γ x) = γ.hom.functionFieldIso.hom.hom (M.ffEquiv x) := by
  change M.ffEquiv (M.ffEquiv.symm _) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

end
end Fpt.MilneConstant.ShaTate
