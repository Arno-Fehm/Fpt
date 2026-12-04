import Fpt.References.MilneConstant.EllipticSchemePlaces
import Fpt.References.MilneConstant.EllipticPlaceHom
import Fpt.References.MilneConstant.QuasiSectionCurveImage
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw

/-! Realizing the point action of a projective group homomorphism in
TauCeti's Weierstrass endomorphism ring. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry WeierstrassCurve
open CategoryTheory.MonoidalCategory
noncomputable section
universe u
variable {k : Type u} [Field k] [DecidableEq k] (W : WeierstrassCurve k) [W.IsElliptic]
set_option quotPrecheck false
local notation "E" => Over.mk W.projModelOver
attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- Every pointed projective endomorphism acting by a given additive map on
points induces that same map in the function-field model. -/
theorem exists_isogenyHom_of_dominant_projective (q : W.projModel ⟶ W.projModel)
    [IsDominant q] [q.IsOver (Spec (.of k))] (a : W.toAffine.Point →+ W.toAffine.Point)
    (acts : ∀ P, (W.projModelPointsEquiv.symm P).val ≫ q =
      (W.projModelPointsEquiv.symm (a P)).val) :
    ∃ f : TauCeti.Isogeny.Hom W.toAffine W.toAffine, f.pointMapHom = a := by
  let M := projectiveWeierstrassModel W
  let j : W.toAffine.FunctionField →ₐ[k] W.toAffine.FunctionField := {
    toRingHom := W.projModelFunctionFieldEquiv.toRingHom.comp (curveMapPullback W q).toRingHom
    commutes' t := by
      change W.projModelFunctionFieldEquiv (curveMapPullback W q (algebraMap k _ t)) = _
      rw [(curveMapPullback W q).commutes]
      exact W.projModelFunctionFieldEquiv_baseRingToFunctionField t }
  apply TateGraph.exists_hom_of_point_places a j
  intro P t ht
  let x := ellipticClosedPoint W M P
  let y := ellipticClosedPoint W M (a P)
  have image : q x.val = y.val := by
    rw [show x.val = _ from ellipticClosedPoint_rational_section W P,
      show y.val = _ from ellipticClosedPoint_rational_section W (a P)]
    exact congrArg (fun z : Spec (.of k) ⟶ W.projModel => z (IsLocalRing.closedPoint k)) (acts P)
  have hx : modelPlaceEquiv M x = (W.toAffine.pointEquivDegreeOnePlace P).val :=
    (modelPlaceEquiv M).apply_symm_apply _
  have hy : modelPlaceEquiv M y = (W.toAffine.pointEquivDegreeOnePlace (a P)).val :=
    (modelPlaceEquiv M).apply_symm_apply _
  rw [← hx]
  rw [← hy] at ht
  have : IsDominant (show M.C ⟶ M.C from q) := ‹IsDominant q›
  refine modelPlace_pullback_regular M M q x y image j.toRingHom ?_ t ht
  intro v
  change W.projModelFunctionFieldEquiv (q.functionFieldMap
    (W.projModelFunctionFieldEquiv.symm (M.ffEquiv.symm v))) = M.ffEquiv.symm _
  rw [show M.ffEquiv = _ from projectiveWeierstrassModel_field W]
  exact congrArg (fun z : W.projModel.functionField => W.projModelFunctionFieldEquiv (q.functionFieldMap z))
    (W.projModelFunctionFieldEquiv.symm_apply_apply v)

/-- Action on the rational points of this same projective curve. -/
def projectiveEndOnAffine (f : E ⟶ E) [IsMonHom f] :
    W.toAffine.Point →+ W.toAffine.Point := by
  let e := W.projModelPointsMulEquiv
  let post : (𝟙_ (Over (Spec (.of k))) ⟶ E) →* (𝟙_ (Over (Spec (.of k))) ⟶ E) := {
    toFun p := p ≫ f
    map_one' := MonObj.one_comp f
    map_mul' p q := MonObj.mul_comp p q f }
  exact (e.toMonoidHom.comp (post.comp e.symm.toMonoidHom)).toAdditive

theorem projectiveEndOnAffine_section (f : E ⟶ E) [IsMonHom f] (P : W.toAffine.Point) :
    (W.projModelPointsEquiv.symm P).val ≫ f.left =
      (W.projModelPointsEquiv.symm (projectiveEndOnAffine W f P)).val := by
  change _ = (W.projModelPointsMulEquiv.symm (W.projModelPointsMulEquiv
    (W.projModelPointsMulEquiv.symm (Multiplicative.ofAdd P) ≫ f))).left
  rw [W.projModelPointsMulEquiv.symm_apply_apply]
  rfl

/-- The projective group homomorphism and the function-field endomorphism
act identically on every rational point. -/
theorem exists_hom_eq_projectiveEndOnAffine (f : E ⟶ E) [IsMonHom f] :
    ∃ b : TauCeti.Isogeny.Hom W.toAffine W.toAffine, b.pointMapHom = projectiveEndOnAffine W f := by
  have : IsAbelianVariety E := (isAbelianVariety_iff_geometricallyConnected _).mpr
    ⟨inferInstanceAs (IsProper W.projModelOver),inferInstanceAs (Smooth W.projModelOver),
      inferInstanceAs (GeometricallyConnected W.projModelOver)⟩
  have : IsIntegral (E).left := inferInstanceAs (IsIntegral W.projModel)
  have : SmoothOfRelativeDimension 1 (E).hom := inferInstanceAs (SmoothOfRelativeDimension 1 W.projModelOver)
  rcases TateGraph.surjective_or_trivial_to_curve f with hs | rfl
  · have : IsDominant f.left := inferInstance
    have : f.left.IsOver (Spec (.of k)) := ⟨f.w⟩
    exact exists_isogenyHom_of_dominant_projective W f.left _ (projectiveEndOnAffine_section W f)
  · refine ⟨0,AddMonoidHom.ext fun P => ?_⟩
    rw [TauCeti.Isogeny.Hom.pointMapHom_apply, TauCeti.Isogeny.Hom.zero_pointMap]
    change 0 = (W.projModelPointsMulEquiv (_ ≫ (1 : E ⟶ E))).toAdd
    rw [MonObj.comp_one, map_one]
    rfl

end
end Fpt.MilneConstant.ShaTate
