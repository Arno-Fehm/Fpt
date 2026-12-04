import Fpt.References.MilneConstant.ShaLineBundleClassComparison
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! The two descriptions of line-bundle classes have the same tensor
product, since both compute the sheafification of the presheaf tensor product. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules
noncomputable section
variable {X : Scheme.{0}}

private def representativeIso (L : InvertibleSheaf X) :
    (fromSkeleton X.Modules).obj (lineBundleClassToPic (LineBundleClass.mk L)).val ≅ L.obj :=
  eqToIso (congrArg (fromSkeleton X.Modules).obj (lineBundleClassToPic_mk L)) ≪≫
    fromSkeletonToSkeletonIso L.obj

private def tensorRepresentativeIso (L K : InvertibleSheaf X) :
    (InvertibleSheaf.tensorProduct L K).obj ≅ L.obj ⊗ K.obj := by
  letI := SheafOfModules.isMonoidal_W X.sheaf
  exact (SheafOfModules.tensorObjIsoSheafification (R := X.sheaf) L.obj K.obj).symm

theorem lineBundleClassToPic_mul (a b : LineBundleClass X) :
    lineBundleClassToPic (a * b) = lineBundleClassToPic a * lineBundleClassToPic b := by
  obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨K,rfl⟩ := LineBundleClass.mk_surjective b
  rw [← LineBundleClass.mk_tensorProduct]
  apply Pic.eq_iff_nonempty_iso.mpr
  exact ⟨representativeIso _ ≪≫ tensorRepresentativeIso L K ≪≫
    ((representativeIso L) ⊗ᵢ (representativeIso K)).symm ≪≫ (Pic.mulIso _ _).symm⟩

def lineBundleClassMulEquivPic : LineBundleClass X ≃* X.Pic where
  __ := lineBundleClassEquivPic
  map_mul' := lineBundleClassToPic_mul

end
end Fpt.MilneConstant.ShaTate
