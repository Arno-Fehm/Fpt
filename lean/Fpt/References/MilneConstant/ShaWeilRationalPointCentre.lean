import Fpt.References.MilneConstant.ShaWeilProjectivePointCentre

/-! Identification of all degree-one elliptic point divisors with the
images of their scheme sections over an arbitrary field. The centre of
the infinity valuation is excluded from the affine chart by the pole of x. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeierstrassCurve
open HomogeneousLocalization
noncomputable section
universe u
variable {k : Type u} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
attribute [local instance] Classical.decEq

theorem genericX_regular_on_chart (y : W.projModel)
    (hy : y ∈ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)) :
    ∃ b : W.projModel.presheaf.stalk y, W.projModelFunctionFieldEquiv
      (algebraMap (W.projModel.presheaf.stalk y) W.projModel.functionField b) = Affine.genericX W.toAffine := by
  let U := Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)
  let t := Proj.awayToSection _ _ (Away.mk _ (W.toProjective.coord_mem_grading 2) 1 _
    (show W.toProjective.coord 0 ∈ W.toProjective.grading (1 • 1) by simpa using W.toProjective.coord_mem_grading 0))
  refine ⟨W.projModel.presheaf.germ U y hy t,?_⟩
  rw [W.projModel.algebraMap_germ_eq_germToFunctionField]
  have h := W.projModelFunctionFieldEquiv_germToFunctionField_awayToSection_mk (p:=MvPolynomial.X (0:Fin 3))
    (n:=1) (by simpa using W.toProjective.coord_mem_grading 0)
  simpa only [MvPolynomial.aeval_X,Matrix.cons_val_zero,Affine.genericX_def] using h

theorem ellipticClosedPoint_origin_over_field :
    (ellipticClosedPoint W (projectiveWeierstrassModel W) 0).val =
      W.projModelZero (IsLocalRing.closedPoint k) := by
  let M := projectiveWeierstrassModel W
  let v := TauCeti.Place.infinity W.toAffine
  let x := (modelPlaceEquiv M).symm v
  have place : modelPlaceEquiv M x = v := (modelPlaceEquiv M).apply_symm_apply _
  have off : x.val ∉ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := by
    intro onChart
    obtain ⟨b,hb⟩ := genericX_regular_on_chart W x.val onChart
    have mem : Affine.genericX W.toAffine ∈ v.integers := by
      rw [← place,modelPlaceEquiv_integers]
      change Affine.genericX W.toAffine ∈ (M.placeOfPoint x).toValuationSubring.toSubring
      rw [← M.range_stalk_eq]
      refine ⟨b,?_⟩
      change M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField (show M.C.presheaf.stalk x.val from b)) = _
      rw [show M.ffEquiv = W.projModelFunctionFieldEquiv.symm from projectiveWeierstrassModel_field W]
      exact hb
    have le := v.mem_integers_iff.mp mem
    have pole := W.toAffine.one_lt_infinityPlace_X
    rw [IsScalarTower.algebraMap_apply (Polynomial k) W.toAffine.CoordinateRing W.toAffine.FunctionField] at pole
    exact pole.not_ge le
  obtain ⟨s,hs⟩ := (W.mem_range_projModelZero_iff x.val).mpr off
  change (((modelPlaceEquiv M).symm (W.toAffine.pointEquivDegreeOnePlace .zero).val).val) = _
  rw [Affine.coe_pointEquivDegreeOnePlace_zero]
  exact hs.symm.trans (congrArg W.projModelZero (Subsingleton.elim _ _))

theorem ellipticClosedPoint_rational_section (P : W.toAffine.Point) :
    (ellipticClosedPoint W (projectiveWeierstrassModel W) P).val =
      (W.projModelPointsEquiv.symm P).val (IsLocalRing.closedPoint k) := by
  cases P with
  | zero =>
    change (ellipticClosedPoint W (projectiveWeierstrassModel W) 0).val = (W.projModelPointsEquiv.symm 0).val _
    rw [ellipticClosedPoint_origin_over_field,← W.projModelPointsEquiv_projModelZero,W.projModelPointsEquiv.symm_apply_apply]
  | some x y h => rw [ellipticClosedPoint_projective_affine,affinePointSection_eq_equiv]

end
end Fpt.MilneConstant.ShaTate
