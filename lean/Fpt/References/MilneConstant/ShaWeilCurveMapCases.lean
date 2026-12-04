import Fpt.References.MilneConstant.ShaWeilCurveMapFinite
import WeilConjectures.Mathlib.AlgebraicGeometry.ResidueField

/-! A morphism of smooth proper geometric curves is dominant or factors
through an actual constant rational point. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C Y : Scheme.{u}} [C.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral C] [IsIntegral Y] [IsProper (C ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
    (q : C ⟶ Y) [q.IsOver (Spec (.of k))]

theorem curveMap_dominant_or_constant : IsDominant q ∨
    ∃ p : Spec (.of k) ⟶ Y, p ≫ (Y ↘ Spec (.of k)) = 𝟙 _ ∧ q = (C ↘ Spec (.of k)) ≫ p := by
  let η := genericPoint C
  let y := q η
  by_cases same : y = genericPoint Y
  · left
    rw [isDominant_iff,denseRange_iff_closure_range,← Set.univ_subset_iff]
    rw [← (show closure {genericPoint Y} = Set.univ from genericPoint_spec Y)]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨η,same⟩)
  · right
    let π := Y ↘ Spec (.of k)
    have hy := AlgebraicCurve.isClosed_singleton_of_ne_genericPoint π y same
    let p := pointOfClosedPoint π y hy
    have comp : p ≫ π = 𝟙 _ := pointOfClosedPoint_comp π y hy
    have factor : (Y.fromSpecResidueField y ≫ π) ≫ p = Y.fromSpecResidueField y := by
      rw [← SpecMap_residueFieldIsoBase_inv π y hy]
      dsimp only [p,pointOfClosedPoint]
      rw [← Category.assoc,← Spec.map_comp]
      simp
    refine ⟨p,comp,?_⟩
    have above : q ≫ π = ((C ↘ Spec (.of k)) ≫ p) ≫ π := by
      rw [Category.assoc, comp,Category.comp_id]
      exact CategoryTheory.comp_over q _
    apply ext_of_fromSpecResidueField_eq q _ π ({η} : Set C) ?_ ?_ above
    · rw [dense_iff_closure_eq]
      exact genericPoint_spec C
    · rintro x (rfl : x = η)
      let g := C.fromSpecResidueField η
      have image : (g ≫ q) (IsLocalRing.closedPoint (C.residueField η)) = y :=
        congrArg q (C.fromSpecResidueField_apply η _)
      obtain ⟨a,ha⟩ := Scheme.exists_eq_spec_map_comp_fromSpecResidueField (g ≫ q) y image
      change g ≫ q = g ≫ (C ↘ Spec (.of k)) ≫ p
      calc
        g ≫ q = ((g ≫ q) ≫ π) ≫ p := by
          refine ha.trans (Eq.trans ?_ (congrArg (fun z : Spec (C.residueField η) ⟶ Y => (z ≫ π) ≫ p) ha.symm))
          calc
            _ = Spec.map a ≫ ((Y.fromSpecResidueField y ≫ π) ≫ p) :=
              congrArg (Spec.map a ≫ ·) factor.symm
            _ = (Spec.map a ≫ (Y.fromSpecResidueField y ≫ π)) ≫ p :=
              (Category.assoc _ _ _).symm
            _ = _ := congrArg (· ≫ p) (Category.assoc (Spec.map a) (Y.fromSpecResidueField y) π).symm
        _ = _ := by rw [← CategoryTheory.comp_over q (Spec (.of k))]; simp only [Category.assoc,π]

end
end Fpt.MilneConstant.ShaTate
