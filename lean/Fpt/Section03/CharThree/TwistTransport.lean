import Fpt.Section03.CharThree.ShortModelMap
import Fpt.Section03.CharThree.QuarticCocycle
import Fpt.Section03.General.TwoTorsionTransport

/-! Quadratic twisting preserves the actual two-torsion Galois module and
the branch-root cohomology class. The map on elliptic geometric points
scales the affine coordinates by u² and u³. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
open Fpt.EllipticGalois Fpt.Kummer

variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharP L 3] [DecidableEq L]

private def twistScaling {a t s : F} (ha : a≠0) (ht : t≠0) {u : L} (hu : u≠0)
    (hsu : algebraMap F L s=u^2*algebraMap F L t) :
    (TwistCurve (algebraMap F L a) (algebraMap F L t)).Point ≃+
      (TwistCurve (algebraMap F L a) (algebraMap F L s)).Point :=
  shortModelPointEquiv (u:=u) (r:=0) hu (by rw [hsu]; ring) (by rw [hsu]; ring)
    (mul_ne_zero (pow_ne_zero _ ((_root_.map_ne_zero _).2 ht)) ((_root_.map_ne_zero _).2 ha))

/-- The geometric isomorphism from twist t to twist s, with s=u²t. -/
def geometricTwistEquiv {a t s : F} (ha : a≠0) (ht : t≠0) {u : L} (hu : u≠0)
    (hsu : algebraMap F L s=u^2*algebraMap F L t) : Geometric a t L ≃+ Geometric a s L :=
  (toGeometric a t).symm.trans ((twistScaling ha ht hu hsu).trans (toGeometric a s))

/-- On affine coordinates the geometric twist scales by u² and u³. -/
theorem geometricTwistEquiv_some {a t s : F} (ha : a≠0) (ht : t≠0) {u : L} (hu : u≠0)
    (hsu : algebraMap F L s=u^2*algebraMap F L t) {x y : L} (h : ((shortModel (t^2*a) (t^3*a)).toAffine⁄L).Nonsingular x y) :
    ∃ h' : ((shortModel (s^2*a) (s^3*a)).toAffine⁄L).Nonsingular (u^2*x) (u^3*y),
      geometricTwistEquiv ha ht hu hsu (Point.some x y h)=Point.some _ _ h' := by
  obtain ⟨hn,he⟩ := toGeometric_symm_some a t h
  have hA : (algebraMap F L s)^2*algebraMap F L a=u^4*((algebraMap F L t)^2*algebraMap F L a) := by rw [hsu]; ring
  have hB : (algebraMap F L s)^3*algebraMap F L a=u^6*((algebraMap F L t)^3*algebraMap F L a)-(0:L)^3+
    ((algebraMap F L s)^2*algebraMap F L a)*0 := by rw [hsu]; ring
  have ha' : (algebraMap F L t)^2*algebraMap F L a≠0 :=
    mul_ne_zero (pow_ne_zero _ ((_root_.map_ne_zero _).2 ht)) ((_root_.map_ne_zero _).2 ha)
  obtain ⟨hn',he'⟩ := shortModelPointEquiv_some hu hA hB ha' hn
  obtain ⟨hn'',he''⟩ := toGeometric_some a s hn'
  obtain h0 : u^2*x+0=u^2*x := add_zero _
  refine ⟨h0 ▸ hn'',?_⟩
  change toGeometric a s (shortModelPointEquiv hu hA hB ha' ((toGeometric a t).symm (Point.some x y h)))=_
  rw [he,he',he'']
  simp only [add_zero]
  rfl

/-- Scaling carries the resolvent root u₀ to the same root u₀ on the
new two-torsion group, whose affine coordinates are (−su₀,0). -/
theorem geometricTwistEquiv_root {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) {u : L} (hu : u≠0)
    (hsu : algebraMap F L s=u^2*algebraMap F L t) (z : (cubicResolvent a).rootSet L) :
    geometricTwistEquiv ha ht hu hsu (geometricRootPoint ha ht z).val.val=(geometricRootPoint ha hs z).val.val := by
  obtain ⟨h,he⟩ := geometricRootPoint_coords ha ht z
  obtain ⟨_,he'⟩ := geometricTwistEquiv_some ha ht hu hsu h
  obtain ⟨_,he''⟩ := geometricRootPoint_coords ha hs z
  rw [he,he',he'']
  have hx : u^2*(-algebraMap F L t*z.val)= -algebraMap F L s*z.val := by rw [hsu]; ring
  simp only [hx,mul_zero]
  rfl

/-- The Galois action intertwines the two-torsion modules on both twists. -/
theorem geometricTwistEquiv_equivariant_on_two {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    {u : L} (hu : u≠0) (hsu : algebraMap F L s=u^2*algebraMap F L t) :
    EquivariantOnTwo (Γ:=Gal(L/F)) (geometricTwistEquiv ha ht hu hsu) := by
  intro σ P hP
  by_cases hz : P=0
  · simp [hz]
  let q : GeometricTwoTorsion a t L := ⟨P,hP⟩
  let w : {x : GeometricTwoTorsion a t L // x≠0} := ⟨q,fun h => hz (congrArg Subtype.val h)⟩
  obtain ⟨z,hz'⟩ := (geometricRootPoint_bijective ha ht).surjective w
  have hp : (geometricRootPoint ha ht z).val.val=P := congrArg (fun x : {q : GeometricTwoTorsion a t L // q≠0} => x.val.val) hz'
  rw [←hp,geometricTwistEquiv_root ha ht hs hu hsu]
  have hσ := congrArg Subtype.val (geometricRootPoint_equivariant ha ht σ z)
  change σ • (geometricRootPoint ha ht z).val.val=(geometricRootPoint ha ht (galoisRoot _ σ z)).val.val at hσ
  rw [hσ,geometricTwistEquiv_root ha ht hs hu hsu]
  exact (congrArg Subtype.val (geometricRootPoint_equivariant ha hs σ z)).symm

/-- The two-torsion identification is an additive equivalence of the
actual Galois modules of the two twists. -/
def twistTorsionEquiv {a t s : F} (ha : a≠0) (ht : t≠0)
    {u : L} (hu : u≠0) (hsu : algebraMap F L s=u^2*algebraMap F L t) :
    GeometricTwoTorsion a t L ≃+ GeometricTwoTorsion a s L :=
  twoTorsionCongr (geometricTwistEquiv ha ht hu hsu)

theorem twistTorsionEquiv_smul {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    {u : L} (hu : u≠0) (hsu : algebraMap F L s=u^2*algebraMap F L t)
    (σ : Gal(L/F)) (P : GeometricTwoTorsion a t L) :
    twistTorsionEquiv ha ht hu hsu (σ • P)=σ • twistTorsionEquiv ha ht hu hsu P :=
  Subtype.ext (geometricTwistEquiv_equivariant_on_two ha ht hs hu hsu σ P.val P.property)

/-- The induced isomorphism between the two H¹ groups of E[2]. -/
def twistHOneTwo [Algebra.IsIntegral F L] {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    {u : L} (hu : u≠0) (hsu : algebraMap F L s=u^2*algebraMap F L t) :
    HOneTwo (coboundary Gal(L/F) (Geometric a t L)) ≃+ HOneTwo (coboundary Gal(L/F) (Geometric a s L)) :=
  transportHOneTwo _ (geometricTwistEquiv_equivariant_on_two ha ht hs hu hsu)

private theorem geometricTwistEquiv_branch {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    {u : L} (hu : u≠0) (hsu : algebraMap F L s=u^2*algebraMap F L t) {τ : L} (hτ : τ^2=algebraMap F L t)
    (r : BranchRoots (algebraMap F L a)) :
    geometricTwistEquiv ha ht hu hsu (geometricBranch ha ht hτ r)=
      geometricBranch ha hs (τ:=u*τ) (by rw [mul_pow,hτ,hsu]) r := by
  have hτ' : (u*τ)^2=algebraMap F L s := by rw [mul_pow,hτ,hsu]
  obtain ⟨hn,he⟩ := geometricChart_coords ha ht hτ (branch_onQuartic _ _ r)
  obtain ⟨_,he'⟩ := geometricTwistEquiv_some ha ht hu hsu hn
  obtain ⟨_,he''⟩ := geometricChart_coords ha hs hτ' (branch_onQuartic _ _ r)
  change geometricBranch ha ht hτ r=_ at he
  change geometricBranch ha hs hτ' r=_ at he''
  rw [he,he',he'']
  have hx : u^2*coverX (algebraMap F L t) τ r.val 0=coverX (algebraMap F L s) (u*τ) r.val 0 := by
    rw [hsu]; unfold coverX; ring
  have hy : u^3*coverY (algebraMap F L t) τ r.val 0=coverY (algebraMap F L s) (u*τ) r.val 0 := by
    rw [hsu]; unfold coverY; ring
  simp only [hx,hy]
  rfl

/-- The degree-two root torsor marks the same class under quadratic twisting. -/
theorem twistHOneTwo_branchClass [CharP F 3] [Algebra.IsIntegral F L] {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    {u : L} (hu : u≠0) (hsu : algebraMap F L s=u^2*algebraMap F L t) {τ η : L}
    (hτ : τ^2=algebraMap F L t) (hη : η^2=algebraMap F L s) (r r' : BranchRoots (algebraMap F L a)) :
    (twistHOneTwo ha ht hs hu hsu) (branchClass ha ht hτ r)=branchClass ha hs hη r' := by
  have h' : (u*τ)^2=algebraMap F L s := by rw [mul_pow,hτ,hsu]
  rw [←branchClass_independent ha hs h' hη r r']
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  apply Subtype.ext
  funext σ
  change geometricTwistEquiv ha ht hu hsu (geometricBranch ha ht hτ (conjBranch σ r)-geometricBranch ha ht hτ r)=
    geometricBranch ha hs h' (conjBranch σ r)-geometricBranch ha hs h' r
  rw [map_sub,geometricTwistEquiv_branch ha ht hs hu hsu hτ,geometricTwistEquiv_branch ha ht hs hu hsu hτ]

/-- Both square roots of the twist factor give the same map on the
two-torsion Galois cohomology. -/
theorem twistHOneTwo_independent [Algebra.IsIntegral F L] {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    {u v : L} (hu : u≠0) (hv : v≠0) (hsu : algebraMap F L s=u^2*algebraMap F L t)
    (hsv : algebraMap F L s=v^2*algebraMap F L t) :
    twistHOneTwo ha ht hs hu hsu=twistHOneTwo ha ht hs hv hsv := by
  apply transportHOneTwo_congr
  intro P hP
  by_cases hz : P=0
  · simp [hz]
  let q : GeometricTwoTorsion a t L := ⟨P,hP⟩
  let w : {x : GeometricTwoTorsion a t L // x≠0} := ⟨q,fun h => hz (congrArg Subtype.val h)⟩
  obtain ⟨z,hz'⟩ := (geometricRootPoint_bijective ha ht).surjective w
  have hp : (geometricRootPoint ha ht z).val.val=P := congrArg (fun x : {q : GeometricTwoTorsion a t L // q≠0} => x.val.val) hz'
  rw [←hp,geometricTwistEquiv_root ha ht hs hu hsu,geometricTwistEquiv_root ha ht hs hv hsv]

end
end Fpt.CharThree
