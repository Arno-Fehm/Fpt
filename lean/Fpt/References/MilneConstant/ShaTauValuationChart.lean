import Fpt.References.MilneConstant.ShaWeilAffineChartSection
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Specialization of the tautological projective point at a normalized place. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme WeierstrassCurve IsDedekindDomain
open TauCeti.AlgebraicGeometry HomogeneousLocalization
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
attribute [local instance] Classical.decEq
local instance : IsDedekindDomain W.toAffine.CoordinateRing :=
  have := Affine.isIntegrallyClosed_coordinateRing W.toAffine
  W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed

theorem tau_genericX_regular_on_chart (y : W.projModel)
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


private def tauStalkIntegers (x : CodimensionOnePoint W.projModel) :
    W.projModel.presheaf.stalk x.val ≃+* (W.projModelCodimensionOnePointEquivPlace x).integers := by
  let v := W.projModelCodimensionOnePointEquivPlace x
  let j := W.projModelFunctionFieldEquiv.toRingHom.comp
    (algebraMap (W.projModel.presheaf.stalk x.val) W.projModel.functionField)
  let b := j.codRestrict v.integers.toSubring (fun t =>
    (W.mem_integers_projModelCodimensionOnePointEquivPlace_iff _ _).mpr ⟨t,rfl⟩)
  refine RingEquiv.ofBijective b ⟨?_,?_⟩
  · intro t u he
    exact (W.projModelFunctionFieldEquiv.injective.comp (IsFractionRing.injective _ _)) (congrArg Subtype.val he)
  · intro u
    obtain ⟨t,ht⟩ := (W.mem_integers_projModelCodimensionOnePointEquivPlace_iff _ _).mp u.property
    exact ⟨t,Subtype.ext ht⟩

private theorem tauValuativeCentre (v : TauCeti.Place k W.toAffine.FunctionField)
    (g : Spec (.of v.integers) ⟶ W.projModel)
    (generic : Spec.map (CommRingCat.ofHom v.integers.subtype) ≫ g =
      Spec.map (CommRingCat.ofHom W.projModelFunctionFieldEquiv.toRingHom) ≫ W.projModel.fromSpecStalk (genericPoint W.projModel)) :
    g (IsLocalRing.closedPoint v.integers) = (W.projModelCodimensionOnePointEquivPlace.symm v).val := by
  obtain ⟨x,rfl⟩ := W.projModelCodimensionOnePointEquivPlace.surjective v
  let v := W.projModelCodimensionOnePointEquivPlace x
  let e := tauStalkIntegers W x
  let i := Spec.map (CommRingCat.ofHom v.integers.subtype)
  let f := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ W.projModel.fromSpecStalk x.val
  have : IsDominant i := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical v.integers.subtype).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)⟩
  have : W.projModel.IsSeparated := by
    constructor
    rw [← terminal.comp_from W.projModelOver]
    infer_instance
  have eq : g = f := by
    apply ext_of_isDominant i
    refine generic.trans ?_
    dsimp only [i,f]
    rw [← Spec.map_comp_assoc,← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x.val),← Spec.map_comp_assoc]
    rfl
  rw [W.projModelCodimensionOnePointEquivPlace.symm_apply_apply,eq]
  change W.projModel.fromSpecStalk x.val ((Spec.map (CommRingCat.ofHom e.toRingHom)) (IsLocalRing.closedPoint _)) = _
  have : IsLocalHom (CommRingCat.ofHom e.toRingHom).hom := ⟨fun a h => by
    change IsUnit (e a) at h
    have a' : IsUnit (e.symm (e a)) := h.map e.symm.toMonoidHom
    exact e.symm_apply_apply a ▸ a'⟩
  rw [Spec_closedPoint,W.projModel.fromSpecStalk_closedPoint]

theorem tauPlace_affine_section {x y : k} (h : W.toAffine.Nonsingular x y) :
    (W.projModelCodimensionOnePointEquivPlace.symm
      (TauCeti.Place.ofPrime k W.toAffine.FunctionField (Affine.CoordinateRing.pointPlace h.1))).val =
      W.projModelAffinePoint h.1 (IsLocalRing.closedPoint k) := by
  let p := Affine.CoordinateRing.pointPlace h.1
  let v := TauCeti.Place.ofPrime k W.toAffine.FunctionField p
  let i := primeLift (k:=k) (L:=W.toAffine.FunctionField) p
  let g := Spec.map (CommRingCat.ofHom i) ≫ W.tautologicalPoint
  have center := tauValuativeCentre W v g (by
    change (Spec.map _ ≫ Spec.map _ ≫ W.tautologicalPoint) = _
    rw [← Spec.map_comp_assoc]
    exact tautological_generic_section W)
  have residue := primeLift_closed (L:=W.toAffine.FunctionField) p (chartEvaluate W h.1).toRingHom
    ((Affine.CoordinateRing.ker_evalAlgHom_eq_XYIdeal (show (W⁄k).toAffine.Equation x y by
      simpa only [WeierstrassCurve.baseChange,Algebra.algebraMap_self,WeierstrassCurve.map_id] using h.1)).trans
      (Affine.CoordinateRing.pointPlace_asIdeal h.1).symm)
  exact center.symm.trans ((congrArg W.tautologicalPoint residue).trans
    (congrArg (fun s : Spec (.of k) ⟶ W.projModel => s (IsLocalRing.closedPoint k)) (tautological_closed_section W h.1)))

theorem tauPlace_zero_section :
    (W.projModelCodimensionOnePointEquivPlace.symm (TauCeti.Place.infinity W.toAffine)).val =
      W.projModelZero (IsLocalRing.closedPoint k) := by
  let v := TauCeti.Place.infinity W.toAffine
  let x := W.projModelCodimensionOnePointEquivPlace.symm v
  have off : x.val ∉ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := by
    intro onChart
    obtain ⟨b,hb⟩ := tau_genericX_regular_on_chart W x.val onChart
    have mem : Affine.genericX W.toAffine ∈ v.integers := by
      rw [← W.projModelCodimensionOnePointEquivPlace.apply_symm_apply v]
      exact (W.mem_integers_projModelCodimensionOnePointEquivPlace_iff _ _).mpr ⟨b,hb⟩
    have pole := W.toAffine.one_lt_infinityPlace_X
    rw [IsScalarTower.algebraMap_apply (Polynomial k) W.toAffine.CoordinateRing W.toAffine.FunctionField] at pole
    exact pole.not_ge (v.mem_integers_iff.mp mem)
  obtain ⟨s,hs⟩ := (W.mem_range_projModelZero_iff x.val).mpr off
  exact hs.symm.trans (congrArg W.projModelZero (Subsingleton.elim _ _))

theorem tauPlace_rational_section (P : W.toAffine.Point) :
    (W.projModelCodimensionOnePointEquivPlace.symm (W.toAffine.pointEquivDegreeOnePlace P).val).val =
      (W.projModelPointsEquiv.symm P).val (IsLocalRing.closedPoint k) := by
  cases P with
  | zero =>
    rw [Affine.coe_pointEquivDegreeOnePlace_zero,tauPlace_zero_section,← Affine.Point.zero_def,
      ← W.projModelPointsEquiv_projModelZero,W.projModelPointsEquiv.symm_apply_apply]
  | some x y h => rw [Affine.coe_pointEquivDegreeOnePlace_some,tauPlace_affine_section W h,affinePointSection_eq_equiv W h]

end
end Fpt.MilneConstant.ShaTate
