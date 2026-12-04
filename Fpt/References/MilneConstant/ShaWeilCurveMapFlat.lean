import Fpt.References.MilneConstant.ShaWeilCurveMapCases
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

/-! The finite flat and constant alternatives for a map of proper curves. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k : Type u} [Field k] {C Y : Scheme.{u}} [C.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral C] [IsIntegral Y] [IsProper (C ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
    (q : C ⟶ Y) [q.IsOver (Spec (.of k))]

include k in
theorem flat_curveMap_of_dominant [IsDominant q] : Flat q := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field _).2 (by
      exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (Y ↘ Spec (.of k)) 1)
  exact q.flat_of_isDominant_of_smooth (Y ↘ Spec (.of k))

theorem curveMap_finiteFlat_or_constant [IsAlgClosed k] :
    (IsFinite q ∧ Flat q) ∨ ∃ p : Spec (.of k) ⟶ Y,
      p ≫ (Y ↘ Spec (.of k)) = 𝟙 _ ∧ q = (C ↘ Spec (.of k)) ≫ p := by
  rcases curveMap_dominant_or_constant (k:=k) q with h | h
  · exact Or.inl ⟨finite_curveMap_of_dominant (k:=k) q, flat_curveMap_of_dominant (k:=k) q⟩
  · exact Or.inr h

end
end Fpt.MilneConstant.ShaTate
