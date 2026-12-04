import Fpt.References.MilneConstant.ShaWeilAffineChartSection
import Fpt.References.MilneConstant.ShaProjectiveWeierstrassModel
import Fpt.References.MilneConstant.ShaWeilValuativeCentre
import Fpt.References.MilneConstant.ShaWeilEllipticModel

/-! The point divisor of the normalized Weil function is supported on
the actual rational section of the projective Weierstrass curve. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeierstrassCurve IsDedekindDomain
open scoped WeierstrassCurve.Affine
noncomputable section
universe u
variable {k L R : Type u} [Field k] [Field L] [CommRing R] [IsDedekindDomain R]
    [Algebra k R] [Algebra R L] [IsFractionRing R L] [Algebra k L] [IsScalarTower k R L]

private def primeLift (v : HeightOneSpectrum R) : R →+* (TauCeti.Place.ofPrime k L v).integers :=
  (algebraMap R L).codRestrict _ (TauCeti.Place.algebraMap_mem_integers_ofPrime k L v)

private theorem primeLift_closed (v : HeightOneSpectrum R) (evaluation : R →+* k)
    (ker : RingHom.ker evaluation = v.asIdeal) :
    (Spec.map (CommRingCat.ofHom (primeLift (k:=k) (L:=L) v)))
        (IsLocalRing.closedPoint (TauCeti.Place.ofPrime k L v).integers) =
      (Spec.map (CommRingCat.ofHom evaluation)) (IsLocalRing.closedPoint k) := by
  apply PrimeSpectrum.ext
  ext t
  change primeLift (k:=k) (L:=L) v t ∈ IsLocalRing.maximalIdeal _ ↔ evaluation t ∈ IsLocalRing.maximalIdeal k
  rw [TauCeti.Place.mem_maximalIdeal_iff_valuation_lt_one,IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]
  change (TauCeti.Place.ofPrime k L v).valuation (algebraMap R L t) < 1 ↔ evaluation t = 0
  rw [TauCeti.Place.valuation_ofPrime_algebraMap_lt_one_iff,← ker]
  rfl

variable (W : WeierstrassCurve k) [W.IsElliptic]
attribute [local instance] Classical.decEq modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
local instance : IsDedekindDomain W.toAffine.CoordinateRing :=
  have := Affine.isIntegrallyClosed_coordinateRing W.toAffine
  W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed

theorem ellipticClosedPoint_projective_affine {x y : k} (h : W.toAffine.Nonsingular x y) :
    (ellipticClosedPoint W (projectiveWeierstrassModel W) (.some x y h)).val =
      W.projModelAffinePoint h.1 (IsLocalRing.closedPoint k) := by
  let p := Affine.CoordinateRing.pointPlace h.1
  let v := TauCeti.Place.ofPrime k W.toAffine.FunctionField p
  let i := primeLift (k:=k) (L:=W.toAffine.FunctionField) p
  let g := Spec.map (CommRingCat.ofHom i) ≫ W.tautologicalPoint
  have center := model_valuative_centre (projectiveWeierstrassModel W) v g (by
    change (Spec.map _ ≫ Spec.map _ ≫ W.tautologicalPoint) = _
    rw [← Spec.map_comp_assoc,projectiveWeierstrassModel_field]
    exact tautological_generic_section W)
  have residue := primeLift_closed (L:=W.toAffine.FunctionField) p (chartEvaluate W h.1).toRingHom
    ((Affine.CoordinateRing.ker_evalAlgHom_eq_XYIdeal (show (W⁄k).toAffine.Equation x y by
      simpa only [WeierstrassCurve.baseChange,Algebra.algebraMap_self,WeierstrassCurve.map_id] using h.1)).trans
      (Affine.CoordinateRing.pointPlace_asIdeal h.1).symm)
  change (((modelPlaceEquiv (projectiveWeierstrassModel W)).symm (W.toAffine.pointEquivDegreeOnePlace (.some x y h)).val).val) = _
  rw [Affine.coe_pointEquivDegreeOnePlace_some]
  exact center.symm.trans ((congrArg W.tautologicalPoint residue).trans
    (congrArg (fun s : Spec (.of k) ⟶ W.projModel => s (IsLocalRing.closedPoint k)) (tautological_closed_section W h.1)))

variable [IsAlgClosed k]

theorem ellipticClosedPoint_projective_section (P : W.toAffine.Point) :
    (ellipticClosedPoint W (projectiveWeierstrassModel W) P).val =
      (W.projModelPointsEquiv.symm P).val (IsLocalRing.closedPoint k) := by
  let a := ellipticClosedPointEquiv W (projectiveWeierstrassModel W)
  let b := W.projModelPointsEquiv.symm.trans (pointEquivClosedPoint W.projModelOver)
  have affine {x y : k} (h : W.toAffine.Nonsingular x y) : a (.some x y h) = b (.some x y h) := by
    apply Subtype.ext
    exact (ellipticClosedPoint_projective_affine W h).trans (congrArg (fun s : Spec (.of k) ⟶ W.projModel =>
      s (IsLocalRing.closedPoint k)) (affinePointSection_eq_equiv W h)).symm
  change (a P).val = (b P).val
  apply congrArg Subtype.val
  cases P with
  | some x y h => exact affine h
  | zero =>
    obtain ⟨Q,hQ⟩ := b.surjective (a .zero)
    cases Q with
    | zero => exact hQ.symm
    | some x y h => cases a.injective ((affine h).trans hQ)

theorem ellipticClosedPoint_projective_origin :
    (ellipticClosedPoint W (projectiveWeierstrassModel W) 0).val = W.projModelZero (IsLocalRing.closedPoint k) := by
  rw [ellipticClosedPoint_projective_section,← W.projModelPointsEquiv_projModelZero,W.projModelPointsEquiv.symm_apply_apply]

/-- The point-to-Picard map sends a section to the line bundle of that
section minus the actual zero section on the projective curve. -/
theorem ellipticPointPicard_projective_section (P : W.toAffine.Point) :
    (ellipticPointPicard W (projectiveWeierstrassModel W) P).val =
      Divisor.toPic k (projectiveWeierstrassModel W).C
        (Finsupp.single (pointEquivClosedPoint W.projModelOver (W.projModelPointsEquiv.symm P)) 1 -
         Finsupp.single (pointEquivClosedPoint W.projModelOver ⟨W.projModelZero,W.projModelZero_projModelOver⟩) 1) := by
  rw [ellipticPointPicard_apply]
  exact congrArg₂ (fun x y => Divisor.toPic k (projectiveWeierstrassModel W).C
    (Finsupp.single x 1 - Finsupp.single y 1))
    (Subtype.ext (ellipticClosedPoint_projective_section W P))
    (Subtype.ext (ellipticClosedPoint_projective_origin W))

end
end Fpt.MilneConstant.ShaTate
