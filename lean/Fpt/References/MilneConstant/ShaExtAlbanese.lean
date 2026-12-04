import Fpt.References.MilneConstant.ConstantMapsCurve
import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese

/-! Splitting an abelian-variety extension from a lift of the generic Abel–Jacobi point. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj

universe u
variable {k : Type u} [Field k] {C : Over (Spec (.of k))}
variable {x : 𝟙_ (Over (Spec (.of k))) ⟶ C} {J B : AbelianVariety k}
variable {a : C ⟶ J.toOver}

/-- An arbitrary lift of a pointed Albanese morphism can be translated by its value at the
base point. Its pointed factorization through the Albanese is a homomorphic section. -/
theorem isSplitEpi_iff_albanese_lifts (ha : IsAlbanese x a) (d : B ⟶ J) :
    IsSplitEpi d ↔ ∃ f : C ⟶ B.toOver, f ≫ Hom.toOverHom d = a := by
  constructor
  · intro h
    let := h
    exact ⟨a ≫ Hom.toOverHom (section_ d), by
      rw [Category.assoc, ← Hom.toOverHom_comp, IsSplitEpi.id, Hom.toOverHom_id, Category.comp_id]⟩
  · rintro ⟨f, hf⟩
    let c : C ⟶ B.toOver := toUnit C ≫ x ≫ f
    have hc : x ≫ c = x ≫ f := by
      have he : x ≫ toUnit C = 𝟙 _ := isTerminalTensorUnit.hom_ext _ _
      change x ≫ toUnit C ≫ x ≫ f = _
      rw [← Category.assoc, he, Category.id_comp]
    have hcd : c ≫ Hom.toOverHom d = 1 := by
      change (toUnit C ≫ x ≫ f) ≫ Hom.toOverHom d = 1
      rw [Category.assoc, Category.assoc, hf, ha.comp_eq_one, MonObj.one_eq_one, MonObj.comp_one]
    have hpoint : x ≫ (f / c) = η[B.toOver] := by
      rw [GrpObj.comp_div, hc, div_self', MonObj.one_eq_one]
    refine ⟨⟨⟨ha.lift (f / c) hpoint, ha.hom_ext ?_⟩⟩⟩
    rw [Hom.toOverHom_comp, ← Category.assoc, ha.fac, GrpObj.div_comp, hcd, div_one, hf,
      Hom.toOverHom_id, Category.comp_id]

/-- For a smooth integral pointed curve with its Albanese, the lifting criterion for splitting
an extension of abelian varieties may be tested solely on its function-field point. -/
theorem isSplitEpi_iff_generic_albanese_lifts [IsIntegral C.left]
    [SmoothOfRelativeDimension 1 C.hom] (ha : IsAlbanese x a) (d : B ⟶ J) :
    IsSplitEpi d ↔ ∃ f : ConstantMaps.generic C ⟶ B.toOver,
      f ≫ Hom.toOverHom d = ConstantMaps.genericPoint C ≫ a := by
  rw [isSplitEpi_iff_albanese_lifts ha d]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨ConstantMaps.genericPoint C ≫ f, by rw [Category.assoc, hf]⟩
  · rintro ⟨g, hg⟩
    have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
    have : IsRegular C.left := IsRegular.of_smooth C.hom
    obtain ⟨f, hf⟩ := ConstantMaps.genericPoint_surjective B.toOver
      (Scheme.valuationRing_stalk_of_smoothOfRelativeDimension_one C.hom) g
    refine ⟨f, ConstantMaps.genericPoint_injective J.toOver ?_⟩
    change ConstantMaps.genericPoint C ≫ f ≫ Hom.toOverHom d = _
    change ConstantMaps.genericPoint C ≫ f = g at hf
    rw [← Category.assoc, hf, hg]

end
end Fpt.MilneConstant.ShaExt
