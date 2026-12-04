import Fpt.References.MilneConstant.ShaJacobianCorrespondence
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! Transposing a family of line bundles and subtracting its value at the
origin produces a normalized family on the other curve. Evaluation at a
point is the difference of the original two restrictions. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {S C E : Scheme.{u}} (c : C ⟶ S) (e : E ⟶ S)

def correspondenceSlice (t : S ⟶ E) (ht : t ≫ e = 𝟙 _) (L : (pullback c e).Pic) : C.Pic :=
  Pic.map (pullback.lift (𝟙 C) (c ≫ t) (by simp [ht])) L

private theorem transposeSlice (t : S ⟶ E) (ht : t ≫ e = 𝟙 _) :
    sectionBaseChange e t ht (Over.mk c) ≫ (pullbackSymmetry e c).hom =
      pullback.lift (𝟙 C) (c ≫ t) (by simp [ht]) := by
  apply pullback.hom_ext <;> simp [sectionBaseChange]

def normalizedTranspose (o : S ⟶ E) (ho : o ≫ e = 𝟙 _) (L : (pullback c e).Pic) :
    (picardFunctorNormalized e o ho).toFunctor.obj (.op (Over.mk c)) := by
  let K := Pic.map (pullbackSymmetry e c).hom L /
    (Pic.mapHom (pullback.snd e c)) (correspondenceSlice c e o ho L)
  refine ⟨K,?_⟩
  change (Pic.mapHom (sectionBaseChange e o ho (Over.mk c))) K = 1
  rw [show K = _ / _ from rfl, map_div]
  change Pic.map _ (Pic.map _ L) / Pic.map _ (Pic.map _ _) = 1
  have h := sectionBaseChange_snd e o ho (Over.mk c)
  change sectionBaseChange e o ho (Over.mk c) ≫ pullback.snd e c = 𝟙 C at h
  rw [← Pic.map_comp, ← Pic.map_comp, transposeSlice, h]
  exact (congrArg (fun z => correspondenceSlice c e o ho L / z)
    (Pic.map_id (correspondenceSlice c e o ho L))).trans (div_self' _)

theorem normalizedTranspose_slice (o t : S ⟶ E) (ho : o ≫ e = 𝟙 _) (ht : t ≫ e = 𝟙 _)
    (L : (pullback c e).Pic) :
    Pic.map (sectionBaseChange e t ht (Over.mk c)) (normalizedTranspose c e o ho L).val =
      correspondenceSlice c e t ht L / correspondenceSlice c e o ho L := by
  change (Pic.mapHom (sectionBaseChange e t ht (Over.mk c)))
    (Pic.map (pullbackSymmetry e c).hom L / (Pic.mapHom (pullback.snd e c)) (correspondenceSlice c e o ho L)) = _
  rw [map_div]
  change Pic.map _ (Pic.map _ L) / Pic.map _ (Pic.map _ _) = _
  have h := sectionBaseChange_snd e t ht (Over.mk c)
  change sectionBaseChange e t ht (Over.mk c) ≫ pullback.snd e c = 𝟙 C at h
  rw [← Pic.map_comp, ← Pic.map_comp, transposeSlice, h]
  exact congrArg (fun z => correspondenceSlice c e t ht L / z)
    (Pic.map_id (correspondenceSlice c e o ho L))

end
end Fpt.MilneConstant.ShaTate
