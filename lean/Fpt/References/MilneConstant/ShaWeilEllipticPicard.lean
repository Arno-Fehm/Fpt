import Fpt.References.MilneConstant.ShaWeilPointPicard
import Fpt.References.MilneConstant.ShaWeilFunctions

/-! The class of an actual elliptic point and the line bundle of its
normalized Weil function on a smooth proper geometric model. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open WeierstrassCurve Fpt.MilneConstant.ShaExt
noncomputable section
universe u
variable {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (M : AlgebraicCurve.CurveModel k L)
attribute [local instance] modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian

theorem modelClassPicard_degree (hL : TauCeti.IsFunctionField k L) (c : (TauCeti.Place.orderSystem hL).ClassGroup) :
    (picDegreeHom k M.C ((modelClassPicard M hL c).toMul)).toAdd = TauCeti.Divisor.degreeClass hL c := by
  obtain ⟨D,rfl⟩ := (TauCeti.Place.orderSystem hL).divisorClass_surjective c
  rw [modelClassPicard_apply,picDegreeHom_toPic,TauCeti.Divisor.degreeClass_divisorClass,
    TauCeti.Divisor.degree_apply_of_isAlgClosed hL,Divisor.degree_apply]
  exact Finsupp.sum_equivMapDomain (modelPlaceEquiv M).symm D (fun _ n => n)

/-- The function-field class group identification restricts to the
degree-zero part. -/
def modelClassPicardZero (hL : TauCeti.IsFunctionField k L) :
    (TauCeti.Divisor.degreeClass hL).ker ≃+ (picDegreeHom k M.C).toAdditive.ker where
  toFun c := ⟨modelClassPicard M hL c.1,(modelClassPicard_degree M hL c.1).trans c.2⟩
  invFun x := ⟨(modelClassPicard M hL).symm x.1,by
    rw [AddMonoidHom.mem_ker, ← modelClassPicard_degree, AddEquiv.apply_symm_apply]
    exact x.2⟩
  left_inv c := Subtype.ext ((modelClassPicard M hL).symm_apply_apply _)
  right_inv x := Subtype.ext ((modelClassPicard M hL).apply_symm_apply _)
  map_add' c d := Subtype.ext (map_add _ _ _)

attribute [local instance] Classical.decEq
variable (W : WeierstrassCurve k) [W.IsElliptic]
set_option autoImplicit false
local instance ellipticClassDedekind : IsDedekindDomain W.toAffine.CoordinateRing :=
  have := WeierstrassCurve.Affine.isIntegrallyClosed_coordinateRing W.toAffine
  W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed
variable (model : AlgebraicCurve.CurveModel k (W.toAffine.FunctionField))

/-- The closed point of the smooth model attached to an elliptic point. -/
def ellipticClosedPoint (T : W.toAffine.Point) : closedPoints model.C := by
  exact (modelPlaceEquiv model).symm (W.toAffine.pointEquivDegreeOnePlace T).val

/-- The whole elliptic group identifies with the degree-zero line bundles
on its smooth proper geometric model. -/
def ellipticPointPicard : W.toAffine.Point ≃+ (picDegreeHom k model.C).toAdditive.ker :=
  W.toAffine.pointEquivDegreeZeroDivisorClass.trans (modelClassPicardZero model W.toAffine.isFunctionField)

theorem ellipticPointPicard_apply (T : W.toAffine.Point) :
    (ellipticPointPicard W model T).val =
      Divisor.toPic k model.C (Finsupp.single (ellipticClosedPoint W model T) 1 -
        Finsupp.single (ellipticClosedPoint W model 0) 1) := by
  let D := TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (W.toAffine.pointEquivDegreeOnePlace T).val -
    TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (W.toAffine.pointEquivDegreeOnePlace 0).val
  let D₀ : (TauCeti.Divisor.degree (k:=k) (F:=(W.toAffine.FunctionField))).ker := ⟨D, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree T 0⟩
  have h : W.toAffine.divisorSum D₀ = T := (W.toAffine.divisorSum_ofPoint_sub_ofPoint T 0).trans (sub_zero _)
  rw [WeierstrassCurve.Affine.divisorSum_apply, AddEquiv.symm_apply_eq] at h
  change modelClassPicard model W.toAffine.isFunctionField (W.toAffine.pointEquivDegreeZeroDivisorClass T).val = _
  rw [← h, TauCeti.Divisor.coe_degreeZeroClassHom_apply, modelClassPicard_apply]
  change Divisor.toPic k model.C (modelDivisorEquiv model D) = _
  rw [show D = _ - _ from rfl, map_sub,modelDivisorEquiv_ofPoint,modelDivisorEquiv_ofPoint]
  rfl

/-- The normalized pair of Weil functions gives the indicated elliptic
line bundle, retaining its exact pullback equation on the multiplication cover. -/
theorem exists_weil_functions_picard (N : ℕ) [NeZero N] (hN : (N:k) ≠ 0)
    (T : Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ)) :
    ∃ a g : (W.toAffine.FunctionField)ˣ, ∃ f : DivisorClasses.divisibleDivisor model.C.div N,
      f.1 = Additive.ofMul (Units.map model.ffEquiv.toRingHom.toMonoidHom a) ∧
      ((geometricUnramifiedPowersEquivPic model.C N hN) (QuotientAddGroup.mk' _ f)).val = (ellipticPointPicard W model T.val).val ∧
      ∀ hn : TauCeti.Isogeny.psiFunctionField W (N:ℤ) ≠ 0,
        (g : W.toAffine.FunctionField)^N = (TauCeti.Isogeny.mulByIntIsogeny W hn).fieldPullback (a : W.toAffine.FunctionField) := by
  obtain ⟨a,g,ha,hg⟩ := exists_weil_functions W N hN T
  rw [← WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero, ← WeierstrassCurve.Affine.Point.zero_def,
    natCast_zsmul] at ha
  obtain ⟨f,hf,hclass⟩ := modelKummerClass_picard model W.toAffine.isFunctionField N hN a _ ha
  refine ⟨a,g,f,hf,?_,fun hn => (hg hn).1⟩
  rw [ellipticPointPicard_apply, hclass,modelClassPicard_apply,map_sub,modelDivisorEquiv_ofPoint,modelDivisorEquiv_ofPoint]
  rfl

end
end Fpt.MilneConstant.ShaTate
