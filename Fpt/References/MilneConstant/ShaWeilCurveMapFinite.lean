import Fpt.References.MilneConstant.ShaWeilModelOnScheme
import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
import Nyll.SchemeTheory.FunctionFields.Functoriality
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A dominant morphism of smooth proper integral curves is finite.
The two types of fibres are controlled respectively by the cofinite
topology away from the generic point and by properness. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k : Type u} [Field k] {C Y : Scheme.{u}} [C.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral C] [IsIntegral Y] [IsProper (C ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
    (q : C ⟶ Y) [q.IsOver (Spec (.of k))]

include k in
theorem curveMap_proper : IsProper q := by
  have : IsProper (q ≫ Y ↘ Spec (.of k)) := by rw [CategoryTheory.comp_over]; infer_instance
  exact IsProper.of_comp q (Y ↘ Spec (.of k))

private theorem curve_generic_not_closed (p : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p] :
    ¬ IsClosed ({genericPoint Y} : Set Y) := by
  intro closed
  have h := Scheme.coheight_eq_one_of_isClosed p closed
  have z : Order.coheight (genericPoint Y) = 0 := Order.coheight_eq_zero.mpr (fun _ _ => genericPoint_specializes _)
  exact zero_ne_one (z.symm.trans h)

include k in
theorem finite_curveMap_of_dominant [IsDominant q] : IsFinite q := by
  have : IsProper q := curveMap_proper (k:=k) q
  have : LocallyQuasiFinite q := LocallyQuasiFinite.of_finite_preimage_singleton q (fun y => by
    by_cases hy : IsClosed ({y} : Set Y)
    · have hcl := hy.preimage q.continuous
      have openPoint : (q ⁻¹' ({y} : Set Y))ᶜ.Nonempty := by
        refine ⟨genericPoint C, fun eq => ?_⟩
        have hη : q (genericPoint C) = genericPoint Y :=
          q.map_genericPoint_of_denseRange q.denseRange
        exact curve_generic_not_closed (Y ↘ Spec (.of k)) ((hη.symm.trans eq).symm ▸ hy)
      simpa using
        AlgebraicCurve.finite_compl_of_isOpen (C ↘ Spec (.of k)) ⟨_,hcl.isOpen_compl⟩ openPoint
    · refine (Set.finite_singleton (genericPoint C)).subset fun x hx => ?_
      by_contra ng
      have hx' : IsClosed ({x} : Set C) := AlgebraicCurve.isClosed_singleton_of_ne_genericPoint (C ↘ Spec (.of k)) x ng
      have im := q.isClosedMap _ hx'
      rw [Set.image_singleton,show q x = y from hx] at im
      exact hy im)
  exact IsFinite.of_isProper_of_locallyQuasiFinite q

end
end Fpt.MilneConstant.ShaTate
