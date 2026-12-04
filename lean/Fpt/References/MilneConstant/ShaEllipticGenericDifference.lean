import Fpt.References.MilneConstant.ShaEllipticGenericCurveMap
import Fpt.References.MilneConstant.ShaEllipticTranslatedDivisor
import Fpt.References.MilneConstant.ShaProjectiveBaseChangeGroup

/-! On the generic elliptic fibre the difference morphism translates by the
negative of the point corresponding to the curve map. Its pullback of the
origin line bundle is therefore the line bundle of that point. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicCurve WeierstrassCurve CategoryTheory.MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]

private abbrev pointLine (P : W.toAffine.Point) : W.projModel.Pic :=
  Pic.ofClosedPoint (C := W.projModel) k
    (ellipticClosedPoint W (projectiveWeierstrassModel W) P)

private def pointConstant (P : W.toAffine.Point) :
    Over.mk W.projModelOver ⟶ Over.mk W.projModelOver :=
  Over.homMk (W.projModelOver ≫ (W.projModelPointsEquiv.symm P).val)
    (by simp [Category.assoc, (W.projModelPointsEquiv.symm P).property])

private theorem id_div_eq_comp_inv {D : Type*} [Category D] [CartesianMonoidalCategory D]
    {E : D} [GrpObj E] (a : E ⟶ E) :
    𝟙 E / a = (a / 𝟙 E) ≫ (𝟙 E)⁻¹ := by
  rw [GrpObj.comp_inv, Category.comp_id, inv_div]

private theorem pointConstant_zero : pointConstant W 0 = 1 := by
  let e := Over.mk W.projModelOver
  have h : pointConstant W 0 = toUnit e ≫ W.projModelPointsMulEquiv.symm 1 :=
    Over.OverMorphism.ext rfl
  exact h.trans ((congrArg (fun z => toUnit e ≫ z) (W.projModelPointsMulEquiv.symm.map_one)).trans
    (MonObj.comp_one (toUnit e)))

private theorem inverse_origin :
    Pic.map ((𝟙 (Over.mk W.projModelOver))⁻¹).left (pointLine W 0) = pointLine W 0 := by
  let e := Over.mk W.projModelOver
  let i := 𝟙 e
  let τ : e ⟶ e := pointConstant W 0 / i
  have ref : Pic.map τ.left (pointLine W 0) = pointLine W 0 :=
    translatedDifference_originDivisor W (0 : W.toAffine.Point)
  have eq : τ = i⁻¹ :=
    (congrArg (fun a : e ⟶ e => a / i) (pointConstant_zero W)).trans (one_div i)
  exact (congrArg (fun a : e ⟶ e => Pic.map a.left (pointLine W 0)) eq).symm.trans ref

private theorem rightDifference_origin (P : W.toAffine.Point) :
    Pic.map ((𝟙 (Over.mk W.projModelOver) / pointConstant W P).left) (pointLine W 0) =
      pointLine W P := by
  let e := Over.mk W.projModelOver
  let i := 𝟙 e
  let τ : e ⟶ e := pointConstant W P / i
  exact (congrArg (fun f : e ⟶ e => Pic.map f.left (pointLine W 0))
    (id_div_eq_comp_inv (pointConstant W P))).trans <|
    (Pic.map_comp τ.left (i⁻¹).left (pointLine W 0)).trans <|
    (congrArg (Pic.map τ.left) (inverse_origin W)).trans (translatedDifference_originDivisor W P)

variable {F : Type} [Field F] [Algebra k F] (M : CurveModel k F)

/-- Restriction of the difference family to the generic elliptic fibre is the
degree-zero divisor class of the generic value of the parameter map. -/
theorem ellipticFamilyGenericClass_difference_pointLine
    (q : Over.mk M.toBase ⟶ Over.mk W.projModelOver) :
    ellipticFamilyGenericClass W M (differenceFamily M.toBase W.projModelOver q (pointLine W 0)) =
      pointLine (W.map (algebraMap k F)) (curveMapsEquivFieldPoints M W (Additive.ofMul q)) /
        pointLine (W.map (algebraMap k F)) 0 := by
  let e := W.projModelOver
  let B := W.map (algebraMap k F)
  let p := B.projModelOver
  let u := Spec.map (CommRingCat.ofHom (algebraMap k F))
  let π := W.projModelBaseChange (algebraMap k F)
  let i := (W.isPullback_projModelBaseChange (algebraMap k F)).isoPullback
  let g := genericParameter M
  let l := i.hom ≫ baseChangeMap e g
  let P : B.toAffine.Point := curveMapsEquivFieldPoints M W (Additive.ofMul q)
  have fst : l ≫ pullback.fst e M.toBase = π := by
    simp [l, baseChangeMap, e, i, π]
  have snd : l ≫ pullback.snd e M.toBase = p ≫ arithmeticGenericSource M := by
    simp [l, baseChangeMap, e, i, g, genericParameter, p, B]
  let s : Over.mk (p ≫ u) ⟶ Over.mk (pullback.fst e M.toBase ≫ e) :=
    Over.homMk l (by
      change l ≫ (pullback.fst e M.toBase ≫ e) = p ≫ u
      rw [← Category.assoc, fst]
      exact W.projModelBaseChange_projModelOver _)
  let projE : Over.mk (pullback.fst e M.toBase ≫ e) ⟶ Over.mk e :=
    Over.homMk (pullback.fst e M.toBase) rfl
  let projC : Over.mk (pullback.fst e M.toBase ≫ e) ⟶ Over.mk M.toBase :=
    Over.homMk (pullback.snd e M.toBase) pullback.condition.symm
  let b := projectiveMapsBaseChange W p
  have overE : s ≫ projE = b (𝟙 (Over.mk p)) := by
    apply Over.OverMorphism.ext
    change l ≫ pullback.fst e M.toBase = 𝟙 _ ≫ π
    rw [fst, Category.id_comp]
  have overC : s ≫ (projC ≫ q) = b (pointConstant B P) := by
    apply Over.OverMorphism.ext
    change l ≫ pullback.snd e M.toBase ≫ q.left =
      (p ≫ (B.projModelPointsEquiv.symm P).val) ≫ π
    rw [← Category.assoc, snd, Category.assoc, Category.assoc]
    exact congrArg (fun z => p ≫ z) (curveMapsEquivFieldPoints_section M W q).symm
  have difference : l ≫ differenceMap M.toBase e q =
      (𝟙 (Over.mk p) / pointConstant B P).left ≫ π := by
    change (s ≫ (projE / (projC ≫ q))).left = (b (𝟙 (Over.mk p) / pointConstant B P)).left
    rw [GrpObj.comp_div, map_div, overE, overC]
  have restriction (f : pullback e M.toBase ⟶ W.projModel) :
      ellipticFamilyGenericClass W M (Pic.map f (pointLine W 0)) =
        Pic.map (l ≫ f) (pointLine W 0) := by
    change Pic.map i.hom (Pic.map (baseChangeMap e g) (Pic.map f (pointLine W 0))) = _
    rw [← Pic.map_comp, ← Pic.map_comp]
  rw [differenceFamily, map_div, restriction, restriction, difference, fst, Pic.map_comp]
  rw [show Pic.map π (pointLine W 0) = pointLine B 0 from originDivisor_baseChange W _]
  exact congrArg (fun z : B.projModel.Pic => z / pointLine B 0) (rightDifference_origin B P)

end
end Fpt.MilneConstant.ShaTate
