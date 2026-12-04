import Fpt.References.MilneConstant.SupersingularIsogenies

/-! Endomorphisms defined over the ground field act on the two-adic Tate
module over its separable closure. The constant curve has all of its
two-torsion already over its prime field. -/
namespace Fpt.MilneConstant.Supersingular
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
variable {F K : Type} [Field F] [Field K] [CharP F 3] [CharP K 3]
private local instance elliptic {k : Type} [Field k] [CharP k 3] : (constantModel k).IsElliptic :=
  shortModel_elliptic one_ne_zero
private abbrev Two (A : Type*) [AddCommGroup A] := AddSubgroup.torsionBy A (2:ℤ)

omit [CharP F 3] [CharP K 3] in
theorem base_eq (j : F →+* K) : (constantModel F).map j = constantModel K := by
  simp [constantModel,shortModel_map]

private def castHom {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic] (h : W=V) :
    Isogeny.Hom W W →+* Isogeny.Hom V V := by subst V; exact RingHom.id _

omit [CharP K 3] in
private theorem point_cast {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic] (h : W=V)
    (f : Isogeny.Hom W W) (x : W.toAffine.Point) :
    (castHom h f).pointMap (Point.equivOfEq h x) = Point.equivOfEq h (f.pointMap x) := by subst V; rfl

/-- Base change of algebraic endomorphisms of the constant model. -/
def groundEndomorphism (j : F →+* K) :
    Isogeny.Hom (constantModel F) (constantModel F) →+* AddMonoid.End (E K) :=
  (pointRepresentation (constantModel K)).comp ((castHom (base_eq j)).comp (Isogeny.Hom.mapRingHom j))

theorem groundEndomorphism_at_cast (j : F →+* K) (f : Isogeny.Hom (constantModel F) (constantModel F))
    (x : ((constantModel F).map j).toAffine.Point) :
    groundEndomorphism j f (Point.equivOfEq (base_eq j) x) =
      Point.equivOfEq (base_eq j) ((f.map j).pointMap x) :=
  point_cast (base_eq j) (f.map j) x

/-- The point map on the same constant equation under a field embedding. -/
def basePoint (j : F →+* K) : E F →+ E K where
  toFun x := Point.equivOfEq (base_eq j) (x.mapAlong j j.injective)
  map_zero' := by rw [Point.mapAlong_zero,map_zero]
  map_add' x y := by rw [Point.mapAlong_add,map_add]

theorem basePoint_injective (j : F →+* K) : Function.Injective (basePoint j) :=
  (Point.equivOfEq (base_eq j)).injective.comp (Point.mapAlong_injective j j.injective)

theorem groundEndomorphism_basePoint (j : F →+* K) (f : Isogeny.Hom (constantModel F) (constantModel F)) (x : E F) :
    groundEndomorphism j f (basePoint j x) = basePoint j (f.pointMap x) := by
  change (castHom (base_eq j) (f.map j)).pointMap (Point.equivOfEq _ _) = _
  rw [point_cast, Isogeny.Hom.pointMap_map]; rfl

private theorem basePoint_root (j : F →+* K) (x : F) (hx : x^3=x) (hj : (j x)^3=j x) :
    basePoint j (rootPoint x hx) = rootPoint (j x) hj := by
  change Point.equivOfEq _ ((rootPoint x hx).mapAlong j j.injective) = _
  simp only [rootPoint, Point.mapAlong_some, Point.equivOfEq_some, map_zero]

private def onTwo (j : F →+* K) : Two (E F) →+ Two (E K) :=
  ((basePoint j).comp (Two (E F)).subtype).codRestrict _ (fun x => by
    change (2:ℤ) • basePoint j x.1 = 0
    rw [← map_zsmul, show (2:ℤ) • x.1 =0 from x.2, map_zero])

/-- All four two-torsion points are already rational over the prime field. -/
def twoBaseEquiv (j : F →+* K) : Two (E F) ≃+ Two (E K) := by
  apply AddEquiv.ofBijective (onTwo j)
  refine ⟨fun _ _ h => Subtype.ext (basePoint_injective j (congrArg Subtype.val h)),?_⟩
  intro y
  have root (x : F) (hx : x^3=x) (hy : (j x)^3=j x) (eq : y.1=rootPoint (j x) hy) :
      ∃ x, onTwo j x=y :=
    ⟨⟨rootPoint x hx, rootPoint_two x hx⟩, Subtype.ext ((basePoint_root j x hx hy).trans eq.symm)⟩
  rcases two_torsion_cases y with hz|hz|hz|hz
  · exact ⟨0, (map_zero _).trans (Subtype.ext hz.symm)⟩
  · exact root 0 (by simp) (by simp) (by simpa only [map_zero] using hz)
  · exact root 1 (by simp) (by simp) (by simpa only [map_one] using hz)
  · exact root (-1) (by norm_num) (by rw [map_neg, map_one]; norm_num)
      (by simpa only [map_neg,map_one] using hz)

theorem ground_realizes_two (j : F →+* K) (i : Fˣ) (hi : (i:F)^2 = -1) (f : Two (E K) →+ E K) :
    ∃ g ∈ (groundEndomorphism j).range, ∀ x : Two (E K), g x.1=f x := by
  let e := twoBaseEquiv j
  let v : Two (E K) →+ Two (E K) := f.codRestrict _ (fun x => by
    change (2:ℤ) • f x = 0
    rw [← map_zsmul, show (2:ℤ) • x=0 from Subtype.ext x.2, map_zero])
  let u := (Two (E F)).subtype.comp (e.symm.toAddMonoidHom.comp (v.comp e.toAddMonoidHom))
  obtain ⟨g,hg,agree⟩ := endomorphism_on_two i hi u
  obtain ⟨b,hb⟩ := coordinate_endomorphisms_algebraic i hi hg
  refine ⟨groundEndomorphism j b,⟨b,rfl⟩,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change groundEndomorphism j b (basePoint j x.1) = f (e x)
  rw [groundEndomorphism_basePoint]
  have hb' : b.pointMap x.1=g x.1 := DFunLike.congr_fun hb x.1
  rw [hb',agree]
  exact congrArg Subtype.val (e.apply_symm_apply (v (e x)))

/-- When a square root of `-1` belongs to the ground field, every geometric
Tate endomorphism is in the integral span of ground-field algebraic endomorphisms. -/
theorem ground_tate_span [IsSepClosed K] (j : F →+* K) (i : Fˣ) (hi : (i:F)^2 = -1) :
    Submodule.span ℤ_[2] (tateModule.map (ℓ:=2) '' ((groundEndomorphism j).range : Set (AddMonoid.End (E K)))) = ⊤ := by
  obtain ⟨e⟩ := rank_two (K:=K)
  let : Module.Free ℤ_[2] (tateModule 2 (E K)) := Module.Free.of_equiv e.symm
  let : Module.Finite ℤ_[2] (tateModule 2 (E K)) := Module.Finite.equiv e.symm
  apply tate_span_of_realizes_two constant_divisible constant_divisible (groundEndomorphism j).range.toAddSubgroup
  have at_level (m : ℤ) (hm : m=2) : ∀ f : AddSubgroup.torsionBy (E K) m →+ E K,
      ∃ g ∈ (groundEndomorphism j).range, ∀ x : AddSubgroup.torsionBy (E K) m, g x.1 = f x := by
    subst m; exact ground_realizes_two j i hi
  exact at_level _ (pow_one _)

end
end Fpt.MilneConstant.Supersingular
