import Fpt.References.MilneConstant.ShaWeilPointPlaces
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! A valuative extension of the specified generic point of a curve
model sends the closed point to the closed point of its named place. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L] (M : AlgebraicCurve.CurveModel k L)

theorem modelPlaceEquiv_integers (x : closedPoints M.C) :
    (modelPlaceEquiv M x).integers = (M.placeOfPoint x).toValuationSubring :=
  (M.placeOfPoint x).adicValuation_valuationSubring

private def modelStalkIntoField (x : closedPoints M.C) : M.C.presheaf.stalk x.val →+* L :=
  M.ffEquiv.symm.toRingHom.comp (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField)

private theorem modelStalk_range (v : TauCeti.Place k L) (x : closedPoints M.C)
    (hv : modelPlaceEquiv M x = v) : (modelStalkIntoField M x).range = v.integers.toSubring := by
  rw [← hv,modelPlaceEquiv_integers]
  exact M.range_stalk_eq x

private def modelStalkIntegers (v : TauCeti.Place k L) (x : closedPoints M.C)
    (h : modelPlaceEquiv M x = v) : M.C.presheaf.stalk x.val ≃+* v.integers := by
  let j := modelStalkIntoField M x
  have hr := modelStalk_range M v x h
  let b := j.codRestrict v.integers.toSubring (fun t => hr ▸ j.mem_range_self t)
  refine RingEquiv.ofBijective b ⟨?_,?_⟩
  · intro t u he
    exact (M.ffEquiv.symm.injective.comp (IsFractionRing.injective _ _)) (congrArg Subtype.val he)
  · intro u
    obtain ⟨t,ht⟩ := (show (u:L) ∈ j.range from hr.symm ▸ u.property)
    exact ⟨t,Subtype.ext ht⟩

theorem model_valuative_centre (v : TauCeti.Place k L) (g : Spec (.of v.integers) ⟶ M.C)
    (generic : Spec.map (CommRingCat.ofHom v.integers.subtype) ≫ g =
      Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫ M.C.fromSpecStalk (genericPoint M.C)) :
    g (IsLocalRing.closedPoint v.integers) = ((modelPlaceEquiv M).symm v).val := by
  let x := (modelPlaceEquiv M).symm v
  let e := modelStalkIntegers M v x ((modelPlaceEquiv M).apply_symm_apply v)
  let i := Spec.map (CommRingCat.ofHom v.integers.subtype)
  let f := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ M.C.fromSpecStalk x.val
  have : IsDominant i := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical v.integers.subtype).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)⟩
  have : M.C.IsSeparated := by
    constructor
    rw [← terminal.comp_from M.toBase]
    infer_instance
  have eq : g = f := by
    apply ext_of_isDominant i
    refine generic.trans ?_
    dsimp only [i,f]
    rw [← Spec.map_comp_assoc]
    rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x.val)]
    rw [← Spec.map_comp_assoc]
    rfl
  rw [eq]
  change M.C.fromSpecStalk x.val ((Spec.map (CommRingCat.ofHom e.toRingHom)) (IsLocalRing.closedPoint _)) = _
  have : IsLocalHom (CommRingCat.ofHom e.toRingHom).hom := ⟨fun a h => by
    change IsUnit (e a) at h
    have a' : IsUnit (e.symm (e a)) := h.map e.symm.toMonoidHom
    exact e.symm_apply_apply a ▸ a'⟩
  rw [Spec_closedPoint,M.C.fromSpecStalk_closedPoint]

end
end Fpt.MilneConstant.ShaTate
