import Fpt.References.MilneConstant.ShaTransposedCorrespondence
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! The line bundle on E × C obtained by pulling the origin divisor back under
(x,y) ↦ x − q(y) and dividing by its pullback from E. Its slice at t is the
pullback by q of the translate of the original divisor under x ↦ t − x. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.MonObj
open scoped CategoryTheory.MonObj
noncomputable section
universe u
variable {k : Type u} [Field k] {C E : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) (e : E ⟶ Spec (.of k)) [GrpObj (Over.mk e)]

private abbrev productOver := Over.mk (pullback.fst e c ≫ e)
private def firstOver : productOver c e ⟶ Over.mk e := Over.homMk (pullback.fst e c) rfl
private def secondOver : productOver c e ⟶ Over.mk c := Over.homMk (pullback.snd e c) pullback.condition.symm
private def sliceOver (t : Spec (.of k) ⟶ E) (ht : t ≫ e = 𝟙 _) : Over.mk c ⟶ productOver c e :=
  Over.homMk (sectionBaseChange e t ht (Over.mk c)) (by simp [sectionBaseChange,Category.assoc,ht])
private def constantSection (f : C ⟶ Spec (.of k)) (t : Spec (.of k) ⟶ E) (ht : t ≫ e = 𝟙 _) :
    Over.mk f ⟶ Over.mk e := Over.homMk (f ≫ t) (by simp [Category.assoc,ht])

def differenceMap (q : Over.mk c ⟶ Over.mk e) : pullback e c ⟶ E :=
  (firstOver c e / (secondOver c e ≫ q)).left

def translatedDifference (t : Spec (.of k) ⟶ E) (ht : t ≫ e = 𝟙 _) : E ⟶ E :=
  (constantSection e e t ht / 𝟙 (Over.mk e)).left

theorem differenceMap_slice (q : Over.mk c ⟶ Over.mk e)
    (t : Spec (.of k) ⟶ E) (ht : t ≫ e = 𝟙 _) :
    sectionBaseChange e t ht (Over.mk c) ≫ differenceMap c e q = q.left ≫ translatedDifference e t ht := by
  let s := sliceOver c e t ht
  have fst : s ≫ firstOver c e = q ≫ constantSection e e t ht := by
    apply Over.OverMorphism.ext
    change sectionBaseChange e t ht (Over.mk c) ≫ pullback.fst e c = q.left ≫ e ≫ t
    rw [← Category.assoc,show q.left ≫ e = c from q.w]
    simp [sectionBaseChange]
  have snd : s ≫ secondOver c e = 𝟙 (Over.mk c) := by
    apply Over.OverMorphism.ext
    exact sectionBaseChange_snd e t ht (Over.mk c)
  change (s ≫ (firstOver c e / (secondOver c e ≫ q))).left =
    (q ≫ (constantSection e e t ht / 𝟙 (Over.mk e))).left
  rw [GrpObj.comp_div,GrpObj.comp_div,fst,← Category.assoc,snd,Category.id_comp,Category.comp_id]

def differenceFamily (q : Over.mk c ⟶ Over.mk e) (D : E.Pic) : (pullback e c).Pic :=
  Pic.map (differenceMap c e q) D / Pic.map (pullback.fst e c) D

theorem differenceFamily_slice (q : Over.mk c ⟶ Over.mk e) (D : E.Pic)
    (t : Spec (.of k) ⟶ E) (ht : t ≫ e = 𝟙 _) :
    Pic.map (sectionBaseChange e t ht (Over.mk c)) (differenceFamily c e q D) =
      Pic.map q.left (Pic.map (translatedDifference e t ht) D) := by
  let s := sectionBaseChange e t ht (Over.mk c)
  have f : s ≫ pullback.fst e c = c ≫ t := by simp [s,sectionBaseChange]
  have htD : Pic.map t D = 1 := Subsingleton.elim (h:=Pic.subsingleton_spec_field k) _ _
  change (Pic.mapHom s) (_ / _) = _
  rw [map_div]
  change Pic.map s (Pic.map (differenceMap c e q) D) / Pic.map s (Pic.map (pullback.fst e c) D) = _
  have origin : Pic.map s (Pic.map (pullback.fst e c) D) = 1 :=
    (Pic.map_comp s (pullback.fst e c) D).symm.trans <| (congrArg (fun m => Pic.map m D) f).trans <|
      (Pic.map_comp c t D).trans ((congrArg (Pic.map c) htD).trans (Pic.map_one c))
  rw [origin,div_one]
  exact (Pic.map_comp s (differenceMap c e q) D).symm.trans <|
    (congrArg (fun m => Pic.map m D) (differenceMap_slice c e q t ht)).trans
      (Pic.map_comp q.left (translatedDifference e t ht) D)

/-- Trivialize a family along the origin by dividing out the pullback of its
origin slice. -/
def normalizeAtSection (o : Spec (.of k) ⟶ E) (ho : o ≫ e = 𝟙 _)
    (L : (pullback e c).Pic) : (picardFunctorNormalized e o ho).toFunctor.obj (.op (Over.mk c)) := by
  let s := sectionBaseChange e o ho (Over.mk c)
  let p := Pic.map s L
  refine ⟨L / (Pic.mapHom (pullback.snd e c)) p,?_⟩
  change (Pic.mapHom s) (L / (Pic.mapHom (pullback.snd e c)) p) = 1
  rw [map_div]
  have proj : s ≫ pullback.snd e c = 𝟙 C := sectionBaseChange_snd e o ho (Over.mk c)
  have cancels : Pic.map s (Pic.map (pullback.snd e c) p) = p :=
    (Pic.map_comp s (pullback.snd e c) p).symm.trans <|
      (congrArg (fun m => Pic.map m p) proj).trans (Pic.map_id p)
  change p / Pic.map s (Pic.map (pullback.snd e c) p) = 1
  rw [cancels,div_self']

theorem normalizeAtSection_slice (o t : Spec (.of k) ⟶ E) (ho : o ≫ e = 𝟙 _) (ht : t ≫ e = 𝟙 _)
    (L : (pullback e c).Pic) :
    Pic.map (sectionBaseChange e t ht (Over.mk c)) (normalizeAtSection c e o ho L).val =
      Pic.map (sectionBaseChange e t ht (Over.mk c)) L / Pic.map (sectionBaseChange e o ho (Over.mk c)) L := by
  let s := sectionBaseChange e t ht (Over.mk c)
  let p := Pic.map (sectionBaseChange e o ho (Over.mk c)) L
  change (Pic.mapHom s) (L / (Pic.mapHom (pullback.snd e c)) p) = _
  rw [map_div]
  have proj : s ≫ pullback.snd e c = 𝟙 C := sectionBaseChange_snd e t ht (Over.mk c)
  exact congrArg (fun z => Pic.map s L / z) <|
    (Pic.map_comp s (pullback.snd e c) p).symm.trans <|
      (congrArg (fun m => Pic.map m p) proj).trans (Pic.map_id p)

theorem normalizedDifferenceFamily_slice (q : Over.mk c ⟶ Over.mk e) (D : E.Pic)
    (o t : Spec (.of k) ⟶ E) (ho : o ≫ e = 𝟙 _) (ht : t ≫ e = 𝟙 _) :
    Pic.map (sectionBaseChange e t ht (Over.mk c))
      (normalizeAtSection c e o ho (differenceFamily c e q D)).val =
      Pic.map q.left (Pic.map (translatedDifference e t ht) D / Pic.map (translatedDifference e o ho) D) := by
  rw [normalizeAtSection_slice,differenceFamily_slice,differenceFamily_slice]
  exact ((Pic.mapHom q.left).map_div _ _).symm

end
end Fpt.MilneConstant.ShaTate
