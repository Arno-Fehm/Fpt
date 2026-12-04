import Fpt.References.MilneConstant.SupersingularGroundField
import Fpt.References.MilneConstant.FrobeniusGalois

/-! Endomorphisms defined over the ground field commute with the action
of coefficient automorphisms after extension to the geometric field. -/
namespace Fpt.MilneConstant.Supersingular
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
variable {F K : Type} [Field F] [Field K]

private theorem pointMap_congr (W : WeierstrassCurve F) [W.IsElliptic] (f : Isogeny.Hom W W)
    {i j : F →+* K} (h : i=j) (x : (W.map i).toAffine.Point) :
    (f.map j).pointMap (Point.equivOfEq (congrArg W.map h) x) =
      Point.equivOfEq (congrArg W.map h) ((f.map i).pointMap x) := by
  subst j; rfl

variable [CharP F 3] [CharP K 3]
private local instance elliptic {k : Type} [Field k] [CharP k 3] : (constantModel k).IsElliptic :=
  shortModel_elliptic one_ne_zero

omit [CharP K 3] in
private theorem cast_some_twice {U V W : WeierstrassCurve K} (hu : U=V) (hv : V=W)
    {a b : K} (h : U.toAffine.Nonsingular a b) (h' : W.toAffine.Nonsingular a b) :
    Point.some a b h' = Point.equivOfEq hv (Point.equivOfEq hu (Point.some a b h)) := by
  subst V; subst W; rfl

private theorem coefficient_on_cast (j : F →+* K) (σ : K →+* K) (h : σ.comp j=j)
    (x : ((constantModel F).map j).toAffine.Point) :
    constantCoefficientAction σ (Point.equivOfEq (base_eq j) x) =
      Point.equivOfEq (base_eq j) (Point.equivOfEq (congrArg (constantModel F).map h)
        (x.mapAlong σ σ.injective)) := by
  cases x with
  | zero =>
    change constantCoefficientAction σ (Point.equivOfEq _ 0) = Point.equivOfEq _ (Point.equivOfEq _ ((0 : ((constantModel F).map j).toAffine.Point).mapAlong σ _))
    with_unfolding_all simp only [map_zero, Point.mapAlong_zero]
  | some a b H =>
    rw [Point.equivOfEq_some]
    obtain ⟨_,e⟩ := constantCoefficientAction_some σ _
    rw [e,Point.mapAlong_some]
    exact cast_some_twice _ _ _ _

/-- Every ground-field algebraic endomorphism is Galois equivariant on geometric points. -/
theorem groundEndomorphism_equivariant (j : F →+* K) (σ : K →+* K) (h : σ.comp j=j)
    (f : Isogeny.Hom (constantModel F) (constantModel F)) (x : E K) :
    groundEndomorphism j f (constantCoefficientAction σ x) = constantCoefficientAction σ (groundEndomorphism j f x) := by
  obtain ⟨y,rfl⟩ := (Point.equivOfEq (base_eq j)).surjective x
  rw [coefficient_on_cast j σ h,groundEndomorphism_at_cast,groundEndomorphism_at_cast,
    coefficient_on_cast j σ h]
  apply congrArg (Point.equivOfEq (base_eq j))
  refine (pointMap_congr (constantModel F) f h (y.mapAlong σ σ.injective)).trans ?_
  apply congrArg (Point.equivOfEq (congrArg (constantModel F).map h))
  exact (congrArg (fun g => Isogeny.Hom.pointMap g (y.mapAlong σ σ.injective))
    (Isogeny.Hom.map_map f j σ).symm).trans (Isogeny.Hom.pointMap_map (f.map j) σ y)

end
end Fpt.MilneConstant.Supersingular
