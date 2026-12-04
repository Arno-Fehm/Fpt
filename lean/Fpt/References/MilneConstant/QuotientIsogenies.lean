import Fpt.References.MilneConstant.QuotientAbelianVariety

/-! The two morphisms obtained by descent are isogenies in the sense of
the Weil library, with composites equal to multiplication in both orders. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]

theorem isIsogeny_of_finite_surjective (q : A ⟶ B) [IsMonHom q] [IsFinite q.left] [Surjective q.left] :
    IsIsogeny q where
  isFinite_ker := MorphismProperty.of_isPullback ((GrpObj.isPullback_kerι q).map (Over.forget _))
    (inferInstance : IsFinite q.left)

theorem isogeny_reverse [IsAbelianVariety A] [IsAbelianVariety B] (q : A ⟶ B) (v : B ⟶ A)
    [IsMonHom q] [IsMonHom v] [IsFinite q.left] [Flat q.left] [Surjective q.left]
    {N : ℕ} (pos : 0<N) (hv : q ≫ v=(𝟙 A)^N) :
    IsIsogeny q ∧ IsIsogeny v ∧ v ≫ q=(𝟙 B)^N := by
  have : Epi q := Over.epi_of_epi_left q
  have hvq : v ≫ q=(𝟙 B)^N := by
    apply (cancel_epi q).mp
    rw [←Category.assoc,hv,MonObj.pow_comp,MonObj.comp_pow,Category.id_comp,Category.comp_id]
  have hp : IsIsogeny ((𝟙 B)^N) := isIsogeny_npow_id N pos
  have : IsFinite (v.left ≫ q.left) := by
    change IsFinite (v ≫ q).left
    rw [hvq]; exact IsIsogeny.isFinite _
  have : IsFinite v.left := IsFinite.of_comp v.left q.left
  have : Surjective (q.left ≫ v.left) := by
    change Surjective (q ≫ v).left
    rw [hv]; exact surjective_npow_id A N pos
  have : Surjective v.left := Surjective.of_comp q.left v.left
  exact ⟨isIsogeny_of_finite_surjective q,isIsogeny_of_finite_surjective v,hvq⟩

end
end Fpt.MilneConstant.TateGraph
