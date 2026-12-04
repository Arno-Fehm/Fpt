import Fpt.References.MilneConstant.QuotientRigidIsom
import WeilConjectures.AlgebraicGeometry.ReducedInducedClosedSubscheme
import WeilConjectures.AlgebraicGeometry.GroupScheme.Reduced

/-! Actual abelian image factors of group homomorphisms over a perfect
field. This supplies the image step in complete reducibility arguments. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] [PerfectField k] {A B : Over (Spec (.of k))}
variable [GrpObj A] [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B]

/-- The scheme-theoretic image of a morphism between abelian varieties
has the canonical reduced structure on its closed image. -/
theorem abelian_image_reduced (f : A ⟶ B) : IsReduced f.left.image := by
  have : IsReduced A.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom
  change IsReduced f.left.ker.subscheme
  rw [Scheme.Hom.ker_eq_vanishingIdeal]
  exact (Scheme.IdealSheafData.reduced_induced_closed_subscheme B.left _).2.2.2.1

/-- The scheme-theoretic image is an abelian subvariety, and the original
morphism factors through it by a surjective homomorphism over the field. -/
theorem abelian_image_factor (f : A ⟶ B) [IsMonHom f] :
    ∃ (I : Over (Spec (.of k))) (_hI : GrpObj I), IsAbelianVariety I ∧
      ∃ (p : A ⟶ I) (j : I ⟶ B), IsMonHom p ∧ IsMonHom j ∧
        Surjective p.left ∧ IsClosedImmersion j.left ∧ p ≫ j=f ∧ Set.range j.left=Set.range f.left := by
  obtain ⟨ft,sur,h,hj⟩ := exists_isMonHom_imageι f
  let I := Over.mk (f.left.imageι ≫ B.hom)
  letI : GrpObj I := h
  let j : I ⟶ B := Over.homMk f.left.imageι rfl
  let p : A ⟶ I := Over.homMk f.left.toImage (by simp [I,Over.w f])
  have fac : p ≫ j=f := Over.OverMorphism.ext f.left.toImage_imageι
  have : IsReduced f.left.image := abelian_image_reduced f
  have : Smooth I.hom := smooth_of_grpObj_of_isReduced (f.left.imageι ≫ B.hom)
  have : IsProper I.hom := inferInstanceAs (IsProper (f.left.imageι ≫ B.hom))
  have : ConnectedSpace I.left := f.left.toImage.surjective.connectedSpace f.left.toImage.continuous
  have : IsAbelianVariety I := ⟨⟩
  have : IsMonHom j := hj
  have : Mono j := Over.mono_of_mono_left j
  have hp : IsMonHom p := isMonHom_of_pointed p (by
    apply (cancel_mono j).mp
    rw [Category.assoc,fac,IsMonHom.one_hom f,IsMonHom.one_hom j])
  refine ⟨I,h,inferInstance,p,j,hp,hj,sur,inferInstanceAs (IsClosedImmersion f.left.imageι),fac,?_⟩
  rw [←fac,Over.comp_left]
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨a,rfl⟩ := f.left.toImage.surjective i
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩; exact ⟨p.left a,rfl⟩

end
end Fpt.MilneConstant.TateGraph
