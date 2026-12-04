import Fpt.Section03.CharThree.SignSubfields
import Fpt.Section03.CharThree.TwoTorsion
import Fpt.Section03.General.EllipticGalois
import Fpt.Section03.General.ThreePointAction
import Fpt.Section03.General.TorsionCohomology

/-! The cubic splitting field acts faithfully on the two-torsion of the
quadratic twist. Its permutation action on the three nonzero geometric
points is the full symmetric group. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
open Fpt.EllipticGalois

variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharP F 3] [CharP L 3] [DecidableEq L]

/-- The actual two-torsion of the base change of the twist. -/
abbrev GeometricTwoTorsion (a t : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L] :=
  Fpt.Kummer.torsionTwo (Points (shortModel (t^2*a) (t^3*a)) L)

omit [CharP F 3] [CharP L 3] [DecidableEq L] in
theorem twist_baseChange (a t : F) :
    (shortModel (t^2*a) (t^3*a)).toAffine⁄L =
      TwistCurve (algebraMap F L a) (algebraMap F L t) := by
  change (shortModel _ _).map (algebraMap F L) = shortModel _ _
  rw [shortModel_map]
  simp

omit [CharP F 3] [CharP L 3] [DecidableEq L] in
theorem rootSet_cubic_iff (a : F) (x : L) :
    x ∈ (cubicResolvent a).rootSet L ↔ (cubicResolvent (algebraMap F L a)).IsRoot x := by
  rw [mem_rootSet,and_iff_right (cubicResolvent_monic a).ne_zero]
  simp [cubicResolvent,IsRoot.def]

private theorem torsion_coordinates {K : Type} [Field K] [CharP K 3] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {a t : K} (hW : W=TwistCurve a t)
    (ha : a≠0) (ht : t≠0) (q : NonzeroTwoTorsion W) :
    ∃ (u : K), (cubicResolvent a).IsRoot u ∧
      ∃ h : W.Nonsingular (-t*u) 0, q.val=Point.some _ _ h := by
  subst W
  obtain ⟨u,hu⟩ := (rootToTwoTorsion_bijective ha ht).2 q
  exact ⟨u.val,u.property,_,(congrArg Subtype.val hu).symm⟩

/-- The nonzero two-torsion point with abscissa −tu and ordinate zero. -/
def geometricRootPoint {a t : F} (ha : a≠0) (ht : t≠0)
    (x : (cubicResolvent a).rootSet L) :
    {q : GeometricTwoTorsion a t L // q≠0} := by
  let W := (shortModel (t^2*a) (t^3*a)).toAffine⁄L
  let t' := algebraMap F L t
  have ha' : algebraMap F L a≠0 := (_root_.map_ne_zero (algebraMap F L)).2 ha
  have ht' : t'≠0 := (_root_.map_ne_zero (algebraMap F L)).2 ht
  have hx := (rootSet_cubic_iff a x.val).mp x.property
  have hns : W.Nonsingular (-t'*x.val) 0 := by
    rw [show W=TwistCurve (algebraMap F L a) t' from twist_baseChange a t]
    apply (equation_iff_nonsingular_of_Δ_ne_zero (by
      rw [TwistCurve,shortModel_discriminant]
      exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ht') ha'))).1
    rw [equation_iff]
    simp only [TwistCurve,shortModel,WeierstrassCurve.toAffine,zero_mul,add_zero]
    linear_combination t'^3 * ((cubicResolvent_isRoot _ _).1 hx)
  let P : Points (shortModel (t^2*a) (t^3*a)) L := .some (-t'*x.val) 0 hns
  have htwo : 2 • P=0 := by
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [shortModel,negY]
  exact ⟨⟨P,htwo⟩,fun he => Point.some_ne_zero hns (congrArg Subtype.val he)⟩

omit [CharP F 3] in
theorem geometricRootPoint_coords {a t : F} (ha : a≠0) (ht : t≠0) (x : (cubicResolvent a).rootSet L) :
    ∃ h : ((shortModel (t^2*a) (t^3*a)).toAffine⁄L).Nonsingular (-algebraMap F L t*x.val) 0,
      (geometricRootPoint ha ht x).val.val=Point.some _ _ h := ⟨_,rfl⟩

omit [CharP F 3] in
theorem geometricRootPoint_bijective {a t : F} (ha : a≠0) (ht : t≠0) :
    Function.Bijective (geometricRootPoint (L:=L) ha ht) := by
  have ha' : algebraMap F L a≠0 := (_root_.map_ne_zero (algebraMap F L)).2 ha
  have ht' : algebraMap F L t≠0 := (_root_.map_ne_zero (algebraMap F L)).2 ht
  constructor
  · intro x y he
    have he' := congrArg (fun q : {q : GeometricTwoTorsion a t L // q≠0} => q.val.val) he
    apply Subtype.ext
    exact mul_left_cancel₀ (neg_ne_zero.mpr ht') (Point.some.inj he').1
  · intro q
    let W := (shortModel (t^2*a) (t^3*a)).toAffine⁄L
    have htwo : 2 • q.val.val=0 := q.val.property
    rw [two_nsmul] at htwo
    let z : NonzeroTwoTorsion W := ⟨q.val.val,fun he => q.property (Subtype.ext he),htwo⟩
    obtain ⟨u,hu,hP,he⟩ := torsion_coordinates (twist_baseChange a t) ha' ht' z
    exact ⟨⟨u,(rootSet_cubic_iff a u).2 hu⟩,Subtype.ext (Subtype.ext he.symm)⟩

/-- Acting on the coordinate of a polynomial root. -/
def galoisRoot (f : F[X]) (σ : Gal(L/F)) (x : f.rootSet L) : f.rootSet L :=
  ⟨σ x.val,rootSet_mapsTo σ.toAlgHom x.property⟩

omit [CharP F 3] in
/-- Equivariance of the two-torsion parametrization over any field extension. -/
theorem geometricRootPoint_equivariant {a t : F} (ha : a≠0) (ht : t≠0) (σ : Gal(L/F))
    (x : (cubicResolvent a).rootSet L) :
    σ • (geometricRootPoint ha ht x).val =
      (geometricRootPoint ha ht (galoisRoot _ σ x)).val := by
  apply Subtype.ext
  change Point.some (σ (-algebraMap F L t*x.val)) (σ 0) _ =
    Point.some (-algebraMap F L t*σ x.val) 0 _
  simp only [map_mul,map_neg,map_zero,σ.commutes t]

/-- The cubic splitting field acts as S₃ on the nonzero points of the
actual elliptic two-torsion group. -/
def threePointAction {a t : F} (ha : a≠0) (ht : t≠0)
    (hfull : FullRootAction (cubicResolvent a))
    [DecidableEq (cubicResolvent a).SplittingField] :
    Fpt.JointImage.ThreePointAction Gal((cubicResolvent a).SplittingField/F)
      (GeometricTwoTorsion a t (cubicResolvent a).SplittingField) := by
  classical
  let f := cubicResolvent a
  let E := f.SplittingField
  letI : Fact ((f.map (algebraMap F E)).Splits) := ⟨SplittingField.splits f⟩
  letI : IsGalois F E := IsGalois.of_separable_splitting_field (cubicResolvent_separable ha)
  letI : CharP E 3 := charP_of_injective_algebraMap (algebraMap F E).injective 3
  let ρ := (Polynomial.Gal.galActionHom f E).comp (Polynomial.Gal.restrict f E)
  have hsur := Polynomial.Gal.restrict_surjective f E
  have hrest : Function.Bijective (Polynomial.Gal.restrict f E) :=
    ⟨Finite.injective_iff_surjective.2 hsur,hsur⟩
  let iso := MulEquiv.ofBijective ρ (hfull.comp hrest)
  let r := Equiv.ofBijective (geometricRootPoint (L:=E) ha ht) (geometricRootPoint_bijective ha ht)
  have hc : Fintype.card (f.rootSet E)=3 :=
    (card_rootSet_eq_natDegree (cubicResolvent_separable ha) (SplittingField.splits f)).trans
      (cubicResolvent_degree a)
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨r.symm.trans e,iso.trans e.permCongrHom,?_⟩
  intro σ q
  obtain ⟨x,rfl⟩ := r.surjective q
  have hr : ((ρ σ x).val : E)=σ x.val := Polynomial.Gal.galActionHom_restrict f E σ x
  change σ • (r x).val = (r (e.symm ((e.permCongr (iso σ)) (e (r.symm (r x)))))).val
  simp only [Equiv.symm_apply_apply,Equiv.permCongr_apply]
  change σ • (geometricRootPoint ha ht x).val = (geometricRootPoint ha ht (ρ σ x)).val
  rw [show ρ σ x=galoisRoot _ σ x from Subtype.ext hr]
  exact geometricRootPoint_equivariant ha ht σ x

end
end Fpt.CharThree
