import Fpt.Section03.CharThree.QuarticCocycle

/-! A trivial quartic covering with an infinite rational Jacobian has an
affine rational point off the branch locus. The finitely many excluded
abscissas and the Galois descent of both coordinates are explicit. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial WeierstrassCurve.Affine
open Fpt.EllipticGalois Fpt.Kummer

private def abscissa {K : Type} [Field K] (W : WeierstrassCurve.Affine K) : W.Point → Option K
  | .zero => none
  | .some x _ _ => some x

private theorem finite_fiber {K : Type} [Field K] (W : WeierstrassCurve.Affine K) (x : K) :
    {P : W.Point | abscissa W P=some x}.Finite := by
  classical
  by_cases hn : Set.Nonempty {P : W.Point | abscissa W P=some x}
  · obtain ⟨P,hP⟩ := hn
    cases P with
    | zero => cases hP
    | some u v h =>
      refine ((Set.finite_singleton (-Point.some u v h)).insert (Point.some u v h)).subset ?_
      intro Q hQ
      cases Q with
      | zero => cases hQ
      | some w z h' =>
        have hx : w=u := (Option.some.inj hQ).trans (Option.some.inj hP).symm
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (Point.X_eq_iff (h₁:=h') (h₂:=h)).mp hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Set.finite_empty

private def badAbscissas {K : Type} [Field K] (a t τ : K) : Set K :=
  {t} ∪ ((X:K[X])^2-C (t^2*a)).rootSet K ∪ (fun z => coverX t τ z 0) '' (reciprocalPolynomial a).rootSet K

private theorem badAbscissas_finite {K : Type} [Field K] (a t τ : K) : (badAbscissas a t τ).Finite :=
  ((Set.finite_singleton _).union (rootSet_finite _ _)).union ((rootSet_finite _ _).image _)

variable {K : Type} [Field K] [CharP K 3] [DecidableEq K]

omit [DecidableEq K] in
/-- Outside finitely many abscissas, elliptic points come from quartic
points with both reciprocal coordinates nonzero. -/
private theorem good_affine {a t τ x y : K} (ht : t≠0) (hτ : τ^2=t) (hgood : x∉badAbscissas a t τ)
    (h : y^2=x^3-t^2*a*x+t^3*a) :
    ∃ z v : K, z≠0 ∧ v≠0 ∧ OnQuartic a t z v ∧ coverX t τ z v=x ∧ coverY t τ z v=y := by
  have hxt : x≠t := fun he => hgood (Or.inl (Or.inl he))
  obtain ⟨z,v,hq,hx,hy⟩ := exists_quartic_chart ht hτ hxt h
  refine ⟨z,v,?_,?_,hq,hx,hy⟩
  · rintro rfl
    apply hgood
    apply Or.inl ∘ Or.inr
    apply mem_rootSet.mpr
    refine ⟨X_pow_sub_C_ne_zero (by decide : 0<2) _,?_⟩
    have hv : v^2=t*a := by simpa [OnQuartic] using hq
    have he : x= -τ*v := by simpa [coverX] using hx.symm
    simp only [map_sub,map_pow,aeval_X,aeval_C,Algebra.algebraMap_self_apply,he,neg_mul,neg_sq,mul_pow,hτ,hv]
    ring
  · rintro rfl
    have hz : z^4+z^3+a=0 := by
      apply (mul_eq_zero.mp (show t*(z^4+z^3+a)=0 by simpa [OnQuartic] using hq.symm)).resolve_left ht
    exact hgood (Or.inr ⟨z,mem_rootSet.mpr ⟨(reciprocal_monic a).ne_zero,by
      simpa [reciprocalPolynomial] using hz⟩,hx⟩)

omit [DecidableEq K] in
/-- An infinite family of distinct elliptic points contains one in the
open nonbranch chart of the original quartic. -/
theorem exists_good_coverPoint {S : Type*} [Infinite S] {a t τ : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t)
    (A : S → (TwistCurve a t).Point) (hinj : Function.Injective A) :
    ∃ (s : S) (z v : K) (h : OnQuartic a t z v), z≠0 ∧ v≠0 ∧ coverX t τ z v≠t ∧ coverPoint ha ht hτ z v h=A s := by
  classical
  let W := TwistCurve a t
  let B := badAbscissas a t τ
  let D : Set W.Point := {0} ∪ ⋃ x ∈ B, {P | abscissa W P=some x}
  have hD : D.Finite := (Set.finite_singleton _).union ((badAbscissas_finite a t τ).biUnion (fun x _ => finite_fiber W x))
  obtain ⟨P,⟨s,hs⟩,hP⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finite hD
  cases P with
  | zero => exact (hP (Or.inl rfl)).elim
  | some x y h =>
    have hgood : x∉B := fun hb => hP (Or.inr (Set.mem_iUnion₂.mpr ⟨x,hb,rfl⟩))
    have he : y^2=x^3-t^2*a*x+t^3*a := by
      simpa [W,TwistCurve,shortModel,sub_eq_add_neg] using (equation_iff x y).mp h.1
    obtain ⟨z,v,hz,hv,hq,hx,hy⟩ := good_affine ht hτ hgood he
    refine ⟨s,z,v,hq,hz,hv,?_,?_⟩
    · rw [hx]
      exact fun he => hgood (Or.inl (Or.inl he))
    · rw [hs]
      change Point.some (coverX t τ z v) (coverY t τ z v) _ = Point.some x y h
      simp only [hx,hy]

variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharP F 3] [CharP L 3] [DecidableEq F] [DecidableEq L]
  [Algebra.IsIntegral F L] [IsGalois F L]

/-- A point in the kernel of the forgetful map gives rational affine
coordinates whenever the rational elliptic group is infinite. -/
theorem branchClass_affine_of_forget_eq_zero {a t : F} (ha : a≠0) (ht : t≠0) {τ : L}
    (hτ : τ^2=algebraMap F L t) (r : BranchRoots (algebraMap F L a))
    [Infinite (Geometric a t F)] (hz : forget (coboundary Gal(L/F) (Geometric a t L)) (branchClass ha ht hτ r)=0) :
    ∃ z v : F, z≠0 ∧ v≠0 ∧ OnQuartic a t z v := by
  change QuotientAddGroup.mk' _ (branchCocycle ha ht hτ r).val=0 at hz
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
  let R := shortModel (t^2*a) (t^3*a)
  let e := toGeometric (L:=L) a t
  let Q := geometricBranch ha ht hτ r
  let T (x : Geometric a t F) := (rationalToFixed R L x).val
  have hT : Function.Injective T :=
    Subtype.val_injective.comp (rationalToFixed_bijective R L).1
  let f (x : Geometric a t F) := e.symm (Q-b+T x)
  have hf : Function.Injective f := e.symm.injective.comp (fun _ _ h => hT (add_left_cancel h))
  obtain ⟨x,z,v,hq,hz',hv',hx,hP⟩ := exists_good_coverPoint ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 ht) hτ f hf
  have hchart : geometricChart ha ht hτ z v hq=Q-b+T x :=
    (congrArg e hP).trans (e.apply_symm_apply _)
  have hfix (σ : Gal(L/F)) : z=σ z ∧ v=σ v := by
    have hval := congrFun (congrArg Subtype.val hb) σ
    change σ • b-b=geometricBranch ha ht hτ (conjBranch σ r)-Q at hval
    have hTfix : σ • T x=T x := (fixed_iff Gal(L/F) (Geometric a t L) (T x)).mp (rationalToFixed R L x).property σ
    have hc := geometricChart_difference_conj ha ht hτ hq (branch_onQuartic _ _ r) σ
    simp only [map_zero] at hc
    change σ • (geometricChart ha ht hτ z v hq-Q)=
      geometricChart ha ht hτ (σ z) (σ v) (conj_quartic hq σ)-geometricBranch ha ht hτ (conjBranch σ r) at hc
    have hs : geometricChart ha ht hτ z v hq-Q= -b+T x := by rw [hchart]; abel
    rw [hs,smul_add,smul_neg,hTfix] at hc
    have he : geometricChart ha ht hτ z v hq = geometricChart ha ht hτ (σ z) (σ v) (conj_quartic hq σ) := by
      calc
        _ = (-(σ • b)+T x)+((σ • b-b)+Q) := by rw [hchart]; abel
        _ = _ := by rw [hc,hval]; abel
    have he' := e.injective he
    obtain ⟨hx',hy'⟩ := Point.some.inj he'
    exact quartic_chart_injective ((_root_.map_ne_zero _).2 ht) hτ hx hx' hy'
  obtain ⟨Z,hZ⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr (fun σ => (hfix σ).1.symm)
  obtain ⟨V,hV⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed v).mpr (fun σ => (hfix σ).2.symm)
  refine ⟨Z,V,fun he => hz' (by rw [←hZ,he,map_zero]),fun he => hv' (by rw [←hV,he,map_zero]),?_⟩
  apply (algebraMap F L).injective
  simpa only [map_mul,map_pow,map_add,hV,hZ] using (show v^2=_ from hq)

/-- In the manuscript's original coordinates the ordinate is nonzero. -/
theorem exists_quartic_nonzero_of_forget_eq_zero {a t : F} (ha : a≠0) (ht : t≠0) {τ : L}
    (hτ : τ^2=algebraMap F L t) (r : BranchRoots (algebraMap F L a)) [Infinite (Geometric a t F)]
    (hz : forget (coboundary Gal(L/F) (Geometric a t L)) (branchClass ha ht hτ r)=0) :
    ∃ x y : F, x≠0 ∧ y≠0 ∧ y^2=t*(a*x^4+x+1) := by
  obtain ⟨z,v,hz,hv,h⟩ := branchClass_affine_of_forget_eq_zero ha ht hτ r hz
  refine ⟨1/z,v/z^2,div_ne_zero one_ne_zero hz,div_ne_zero hv (pow_ne_zero _ hz),?_⟩
  have he : v^2=t*(z^4+z^3+a) := h
  field_simp
  linear_combination he

end
end Fpt.CharThree
