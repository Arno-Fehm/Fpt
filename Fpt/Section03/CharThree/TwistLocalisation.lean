import Fpt.Section03.CharThree.QuarticTwists
import Fpt.Section03.CharThree.QuarticLocalisation

/-! The canonical identification on H¹(E[2]) induced by a quadratic twist
commutes with restriction from a field to any extension. The statement uses
the actual localization homomorphism appearing in the definition of Selmer. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.EllipticGalois Fpt.Kummer WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

theorem shortTwist_map {F L : Type} [Field F] [Field L] (j : F →+* L) (a t : F) :
    (shortModel (t^2*a) (t^3*a)).map j=shortModel ((j t)^2*j a) ((j t)^3*j a) := by
  rw [shortModel_map]
  simp only [map_mul,map_pow]

/-- Transporting geometric H¹ along equality of the coefficient models. -/
def modelEqHOneTwo {L : Type} [Field L] {W W' : WeierstrassCurve L} (h : W=W') :
    HOneTwo (geometricCoboundary W) ≃+ HOneTwo (geometricCoboundary W') :=
  transportHOneTwo (sameCurve h) (fun σ P _ => sameCurve_smul h σ P)

/-- The twist map on local cohomology, with the target models written as the
base changes used by the localization of the original global curves. -/
def mappedTwistHOneTwo {F L : Type} [Field F] [Field L] [CharP L 3] (j : F →+* L)
    {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) :
    HOneTwo (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map j)) ≃+
      HOneTwo (geometricCoboundary ((shortModel (s^2*a) (s^3*a)).map j)) :=
  (modelEqHOneTwo (shortTwist_map j a t)).trans
    ((absoluteTwistHOneTwo ((_root_.map_ne_zero j).2 ha) ((_root_.map_ne_zero j).2 ht)
      ((_root_.map_ne_zero j).2 hs)).trans (modelEqHOneTwo (shortTwist_map j a s)).symm)

section Points
variable {K L S T : Type} [Field K] [Field L] [Field S] [Field T]
  [Algebra K L] [Algebra K S] [Algebra K T] [Algebra L T] [Algebra S T]
  [IsScalarTower K S T] [IsScalarTower K L T] [CharP S 3] [CharP T 3]
  [DecidableEq S] [DecidableEq T]

omit [CharP S 3] [CharP T 3] [DecidableEq S] [DecidableEq T] in
private theorem extend_scale {t s : K} {u : S} (e : algebraMap K S s=u^2*algebraMap K S t) :
    algebraMap L T (algebraMap K L s)=(algebraMap S T u)^2*algebraMap L T (algebraMap K L t) := by
  have tower (k : K) : algebraMap S T (algebraMap K S k)=algebraMap L T (algebraMap K L k) :=
    (IsScalarTower.algebraMap_apply K S T k).symm.trans (IsScalarTower.algebraMap_apply K L T k)
  simpa only [map_mul,map_pow,tower] using congrArg (algebraMap S T) e

private theorem shortTwist_baseChange (L : Type) [Field L] [Algebra K L] (a t : K) :
    (shortModel (t^2*a) (t^3*a)).baseChange L =
      shortModel ((algebraMap K L t)^2*algebraMap K L a) ((algebraMap K L t)^3*algebraMap K L a) :=
  shortTwist_map (algebraMap K L) a t

/-- The coordinate isomorphisms commute on all geometric points when the
chosen square root is extended by the same field embedding. -/
private theorem twist_point_extends {a t s : K} (ha : a≠0) (ht : t≠0) {u : S} (hu : u≠0)
    (he : algebraMap K S s=u^2*algebraMap K S t) (P : Geometric a t S) :
    sameCurve (shortTwist_baseChange L a s) (extendPoints (shortModel (s^2*a) (s^3*a)) L S T
      (geometricTwistEquiv ha ht hu he P)) =
      geometricTwistEquiv ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 ht)
        ((_root_.map_ne_zero _).2 hu) (extend_scale (L:=L) (T:=T) he)
        (sameCurve (shortTwist_baseChange L a t) (extendPoints (shortModel (t^2*a) (t^3*a)) L S T P)) := by
  cases P with
  | zero =>
    change (sameCurve (shortTwist_baseChange L a s))
      (extendPoints (shortModel (s^2*a) (s^3*a)) L S T (geometricTwistEquiv ha ht hu he (0:Geometric a t S))) =
      geometricTwistEquiv _ _ _ (extend_scale (L:=L) (T:=T) he) ((sameCurve (shortTwist_baseChange L a t))
        (extendPoints (shortModel (t^2*a) (t^3*a)) L S T (0:Geometric a t S)))
    simp only [map_zero]
  | some x y h =>
    obtain ⟨h₁,e₁⟩ := geometricTwistEquiv_some ha ht hu he h
    obtain ⟨h₂,e₂⟩ := extendPoints_some (shortModel (s^2*a) (s^3*a)) L S T h₁
    obtain ⟨h₃,e₃⟩ := extendPoints_some (shortModel (t^2*a) (t^3*a)) L S T h
    obtain ⟨_,e₄⟩ := geometricTwistEquiv_some ((_root_.map_ne_zero (algebraMap K L)).2 ha)
      ((_root_.map_ne_zero (algebraMap K L)).2 ht) ((_root_.map_ne_zero (algebraMap S T)).2 hu)
      (extend_scale (L:=L) (T:=T) he) ((shortTwist_baseChange L a t) ▸ h₃)
    rw [e₁,e₂,e₃,sameCurve_some (shortTwist_baseChange L a s) h₂,sameCurve_some (shortTwist_baseChange L a t) h₃,e₄]
    simp only [map_mul,map_pow]
    rfl

end Points

set_option maxHeartbeats 1200000 in
/-- Localization and the canonical quadratic-twist isomorphism commute on all
global two-torsion cohomology classes, for every field embedding. -/
theorem fieldLocalisation_absoluteTwist {F L : Type} [Field F] [Field L] [CharP F 3] [CharP L 3]
    (j : F →+* L) {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (z : HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a)))) :
    (fieldLocalisation (shortModel (s^2*a) (s^3*a)) j).hOneTwo (absoluteTwistHOneTwo ha ht hs z) =
      mappedTwistHOneTwo j ha ht hs ((fieldLocalisation (shortModel (t^2*a) (t^3*a)) j).hOneTwo z) := by
  let := j.toAlgebra
  let S := SeparableClosure F
  let T := SeparableClosure L
  let : Algebra F T := ((algebraMap L T).comp j).toAlgebra
  let : IsScalarTower F L T := IsScalarTower.of_algebraMap_eq' rfl
  let k : S →ₐ[F] T := IsSepClosed.lift
  let := k.toAlgebra
  obtain ⟨u,hu,he⟩ := exists_twist_scale ht hs
  have hu' : algebraMap S T u≠0 := (_root_.map_ne_zero _).2 hu
  have he' := extend_scale (L:=L) (T:=T) he
  unfold mappedTwistHOneTwo
  rw [absoluteTwistHOneTwo_eq ha ht hs hu he,absoluteTwistHOneTwo_eq
    ((_root_.map_ne_zero j).2 ha) ((_root_.map_ne_zero j).2 ht) ((_root_.map_ne_zero j).2 hs) hu' he']
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  apply Subtype.ext
  funext σ
  let P := c.val.val (restrictGalois F L S T σ)
  let e : Points ((shortModel (s^2*a) (s^3*a)).map j) T ≃+ Geometric (j a) (j s) T := sameCurve (shortTwist_map j a s)
  change extendPoints (shortModel (s^2*a) (s^3*a)) L S T (geometricTwistEquiv ha ht hu he P) =
    e.symm (geometricTwistEquiv ((_root_.map_ne_zero j).2 ha) ((_root_.map_ne_zero j).2 ht) hu' he'
      (sameCurve (shortTwist_map j a t) (extendPoints (shortModel (t^2*a) (t^3*a)) L S T P)))
  apply e.injective
  rw [e.apply_symm_apply]
  exact twist_point_extends ha ht hu he P

end
end Fpt.CharThree
