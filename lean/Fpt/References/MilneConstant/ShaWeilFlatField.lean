import Fpt.References.MilneConstant.ShaWeilPointPicard
import Fpt.References.MilneConstant.ShaFlatDivisorPicard

/-! Pullback of functions on the specified curve model along a finite
flat morphism, as an algebra homomorphism over the common constant field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.MilneConstant.ShaExt
noncomputable section
universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L] (M : AlgebraicCurve.CurveModel k L)
attribute [local instance] modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
variable {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    (q : C ⟶ M.C) [IsFinite q] [Flat q] [q.IsOver (Spec (.of k))]
    [Algebra k C.functionField]
    (constants : algebraMap k C.functionField = (C ↘ Spec (.of k)).functionFieldConstants)

private theorem flat_generic_germ (s : Γ(M.C,⊤)) :
    q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat (M.C.presheaf.germ ⊤ (genericPoint M.C) trivial s) =
      C.presheaf.germ ⊤ (genericPoint C) trivial (q.appTop s) := by
  change q.stalkMap _ (M.C.presheaf.stalkSpecializes (specializes_of_eq q.divisor_genericPoint_of_flat)
    (M.C.presheaf.germ ⊤ (genericPoint M.C) trivial s)) = _
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  exact q.germ_stalkMap_apply _ _ _ _

/-- The pullback from the given arithmetic presentation of the target
function field to the actual function field of the source. -/
def flatModelFunctionFieldMap : L →ₐ[k] C.functionField where
  __ := (q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat).hom.comp M.ffEquiv.toRingHom
  commutes' t := by
    change q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat (M.ffEquiv (algebraMap k L t)) = _
    rw [M.ffEquiv_algebraMap,constants]
    let s := (Scheme.ΓSpecIso (.of k)).inv t
    change q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat (M.C.presheaf.germ ⊤ (genericPoint M.C) trivial (M.toBase.appTop s)) = _
    rw [flat_generic_germ]
    change C.presheaf.germ ⊤ (genericPoint C) trivial ((M.toBase.appTop ≫ q.appTop) s) =
      C.presheaf.germ ⊤ (genericPoint C) trivial ((C ↘ Spec (.of k)).appTop s)
    rw [← Scheme.Hom.comp_appTop]
    exact congrArg (fun f : C ⟶ Spec (.of k) => C.presheaf.germ ⊤ (genericPoint C) trivial (f.appTop s))
      (CategoryTheory.comp_over q (Spec (.of k)))

end
end Fpt.MilneConstant.ShaTate
