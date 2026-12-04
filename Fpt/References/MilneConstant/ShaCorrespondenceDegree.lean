import Fpt.References.MilneConstant.ShaTransposedCorrespondence
import WeilConjectures.AlgebraicGeometry.Picard.DegreeDecomposition

/-! Transposing the normalized correspondence of a pointed curve produces
a family of degree-zero elliptic line bundles. The degree is constant on
the connected parameter curve and is zero at its base point. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k : Type u} [Field k] {C E : Scheme.{u}} (c : C ⟶ Spec (.of k)) (e : E ⟶ Spec (.of k))
    [IsProper e] [SmoothOfRelativeDimension 1 e] [PreconnectedSpace C]

private theorem transposedSection_baseChange (s : Spec (.of k) ⟶ C) (hs : s ≫ c = 𝟙 _) :
    let b : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk c := Over.homMk s hs
    baseChangeMap e b ≫ (pullbackSymmetry e c).hom =
      pullback.fst e (𝟙 _) ≫ sectionBaseChange c s hs (Over.mk e) := by
  intro b
  apply pullback.hom_ext
  · simp [baseChangeMap,sectionBaseChange,b]
    rw [← Category.assoc, pullback.condition, Category.comp_id]
  · simp [baseChangeMap,sectionBaseChange,b]

private theorem transposedClass_base (s : Spec (.of k) ⟶ C) (hs : s ≫ c = 𝟙 _)
    (L : (picardFunctorNormalized c s hs).toFunctor.obj (.op (Over.mk e))) :
    let b : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk c := Over.homMk s hs
    (picardPresheaf e).map b.op (Pic.map (pullbackSymmetry e c).hom L.val) =
      (1 : (pullback e (𝟙 (Spec (.of k)))).Pic) := by
    intro b
    have hL : Pic.map (sectionBaseChange c s hs (Over.mk e)) L.val = 1 := L.property
    let p := pullback.fst e (𝟙 (Spec (.of k)))
    exact (Pic.map_comp (baseChangeMap e b) (pullbackSymmetry e c).hom L.val).symm.trans <|
      (congrArg (fun m => Pic.map m L.val) (transposedSection_baseChange c e s hs)).trans <|
      (Pic.map_comp p (sectionBaseChange c s hs (Over.mk e)) L.val).trans <|
      (congrArg (Pic.map p) hL).trans (Pic.map_one p)
private theorem degreeZero_of_trivial_at_section {T : Over (Spec (.of k))} [PreconnectedSpace T.left]
    (K : (pullback e T.hom).Pic) (b : Over.mk (𝟙 (Spec (.of k))) ⟶ T)
    (zero : (picardPresheaf e).map b.op K = (1 : (pullback e (𝟙 (Spec (.of k)))).Pic)) (x : T.left) :
    picardPresheafDegree e (T:=T) K x = 0 := by
  let t : Spec (.of k) := IsLocalRing.closedPoint (CommRingCat.of k)
  let deg : LocallyConstant T.left ℤ := ⟨picardPresheafDegree e (T:=T) K,isLocallyConstant_picardPresheafDegree e (T:=T) K⟩
  refine (deg.apply_eq_of_preconnectedSpace x (b.left t)).trans ?_
  exact (picardPresheafDegree_map e b K t).symm.trans
    ((congrArg (fun z => picardPresheafDegree e (T:=Over.mk (𝟙 _)) z t) zero).trans
      (picardPresheafDegree_one e (T:=Over.mk (𝟙 (Spec (.of k)))) t))

private theorem degreeZero_of_twist {T : Over (Spec (.of k))} [PreconnectedSpace T.left]
    (K : (pullback e T.hom).Pic) (N : T.left.Pic) (b : Over.mk (𝟙 (Spec (.of k))) ⟶ T)
    (h : (picardPresheaf e).map b.op K = (1 : (pullback e (𝟙 (Spec (.of k)))).Pic)) :
    K / (Pic.mapHom (pullback.snd e T.hom)) N ∈ (picardSubfunctorDegree e 0).obj (.op T) := by
  apply (mem_picardSubfunctorDegree_iff e 0 (T:=T) _).mpr
  intro x
  let m := Pic.mapHom (pullback.snd e T.hom)
  have heq : K / m N = K * m N⁻¹ :=
    (div_eq_mul_inv K (m N)).trans (congrArg (fun z => K * z) (m.map_inv N).symm)
  exact (congrArg (fun z : (pullback e T.hom).Pic => picardPresheafDegree e (T:=T) z x) heq).trans
    ((congrFun (picardPresheafDegree_mul_map_snd e (T:=T) K N⁻¹) x).trans
      (degreeZero_of_trivial_at_section e K b h x))

theorem transposedCorrespondenceDegreeZero (s : Spec (.of k) ⟶ C) (hs : s ≫ c = 𝟙 _)
    (o : Spec (.of k) ⟶ E) (ho : o ≫ e = 𝟙 _)
    (L : (picardFunctorNormalized c s hs).toFunctor.obj (.op (Over.mk e))) :
    (normalizedTranspose c e o ho L.val).val ∈ (picardSubfunctorDegree e 0).obj (.op (Over.mk c)) := by
  letI : PreconnectedSpace (Over.mk c).left := (inferInstance : PreconnectedSpace C)
  exact degreeZero_of_twist e (T := Over.mk c) (Pic.map (pullbackSymmetry e c).hom L.val)
    (correspondenceSlice c e o ho L.val) (Over.homMk s hs) (transposedClass_base c e s hs L)

end
end Fpt.MilneConstant.ShaTate
