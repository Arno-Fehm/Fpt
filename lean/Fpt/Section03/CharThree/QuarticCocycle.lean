import Fpt.Section03.CharThree.QuarticTorsor

/-! The branch-root cocycle is a continuous crossed homomorphism with
values in two-torsion. A rational point of the reciprocal quartic makes
its image in the elliptic cohomology group a coboundary. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial
open Fpt.EllipticGalois Fpt.Kummer

variable {F L : Type} [Field F] [Field L] [Algebra F L]

/-- A function of the conjugate of a single algebraic element is locally
constant in the Krull topology. -/
theorem continuous_of_one_coordinate [Algebra.IsIntegral F L] {B : Type*} [TopologicalSpace B]
    (b : L) (f : Gal(L/F) → B) (hf : ∀ σ γ : Gal(L/F), σ b=γ b → f σ=f γ) : Continuous f := by
  have hH : IsOpen {σ : Gal(L/F) | σ b=b} := stabilizer_isOpen_of_isIntegral (K:=F) b
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro σ hσ
  have hh : IsOpen {γ : Gal(L/F) | γ b=σ b} := by
    have he : {γ : Gal(L/F) | γ b=σ b}=(fun γ : Gal(L/F) => σ⁻¹*γ) ⁻¹' {δ : Gal(L/F) | δ b=b} := by
      ext γ
      change γ b=σ b ↔ σ.symm (γ b)=b
      exact σ.symm_apply_eq.symm
    rw [he]
    exact hH.preimage (continuous_const.mul continuous_id)
  exact Filter.mem_of_superset (hh.mem_nhds rfl) (fun γ he => by change f γ ∈ U; rw [hf γ σ he]; exact hσ)

variable [CharP F 3] [CharP L 3] [DecidableEq L]

/-- Conjugation of an actual branch root. -/
def conjBranch {a : F} (σ : Gal(L/F)) (r : BranchRoots (algebraMap F L a)) :
    BranchRoots (algebraMap F L a) := by
  refine ⟨σ r.val,?_⟩
  have h : r.val^4+r.val^3+algebraMap F L a=0 := by simpa [reciprocalPolynomial,IsRoot.def] using r.property
  simpa [reciprocalPolynomial,IsRoot.def,σ.commutes a] using congrArg σ h

/-- The root as a geometric elliptic point with the chosen τ-coordinate. -/
def geometricBranch {a t : F} (ha : a≠0) (ht : t≠0) {τ : L} (hτ : τ^2=algebraMap F L t)
    (r : BranchRoots (algebraMap F L a)) : Geometric a t L :=
  geometricChart ha ht hτ r.val 0 (branch_onQuartic _ _ r)

omit [CharP F 3] in
theorem geometricBranch_injective {a t : F} (ha : a≠0) (ht : t≠0) {τ : L} (hτ : τ^2=algebraMap F L t) :
    Function.Injective (geometricBranch ha ht hτ) :=
  (toGeometric a t).injective.comp (branchPoint_injective ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 ht) hτ)

omit [CharP F 3] in
private theorem geometricBranch_double {a t : F} (ha : a≠0) (ht : t≠0) {τ : L} (hτ : τ^2=algebraMap F L t)
    (r : BranchRoots (algebraMap F L a)) :
    2 • geometricBranch ha ht hτ r=toGeometric a t
      (coverCenter ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 ht) hτ) := by
  change 2 • (toGeometric a t) (branchPoint _ _ hτ r)=_
  rw [←map_nsmul,branchPoint_double]

omit [CharP F 3] in
theorem geometricBranch_difference_conj {a t : F} (ha : a≠0) (ht : t≠0) {τ : L} (hτ : τ^2=algebraMap F L t)
    (r s : BranchRoots (algebraMap F L a)) (σ : Gal(L/F)) :
    σ • (geometricBranch ha ht hτ r-geometricBranch ha ht hτ s)=
      geometricBranch ha ht hτ (conjBranch σ r)-geometricBranch ha ht hτ (conjBranch σ s) := by
  simpa only [geometricBranch,conjBranch,map_zero] using geometricChart_difference_conj ha ht hτ
    (branch_onQuartic _ _ r) (branch_onQuartic _ _ s) σ

/-- The canonical continuous two-torsion cocycle associated to a chosen
geometric branch root, σ↦Q(σr)−Q(r). -/
def branchCocycle [Algebra.IsIntegral F L] {a t : F} (ha : a≠0) (ht : t≠0) {τ : L}
    (hτ : τ^2=algebraMap F L t) (r : BranchRoots (algebraMap F L a)) :
    torsionTwo (cocycles Gal(L/F) (Geometric a t L)) := by
  let c (σ : Gal(L/F)) := geometricBranch ha ht hτ (conjBranch σ r)-geometricBranch ha ht hτ r
  have hc : Continuous c := continuous_of_one_coordinate r.val c (fun σ γ he =>
    congrArg (fun s => geometricBranch ha ht hτ s-geometricBranch ha ht hτ r) (Subtype.ext he))
  have hz (σ γ : Gal(L/F)) : c (σ*γ)=c σ+σ • c γ := by
    simp only [c,geometricBranch_difference_conj]
    have he : conjBranch (σ*γ) r=conjBranch σ (conjBranch γ r) := Subtype.ext rfl
    rw [he]
    abel
  let z : cocycles Gal(L/F) (Geometric a t L) := ⟨c,hc,hz⟩
  refine ⟨z,?_⟩
  change 2 • z=0
  apply Subtype.ext
  funext σ
  change 2 • (geometricBranch ha ht hτ (conjBranch σ r)-geometricBranch ha ht hτ r)=0
  rw [nsmul_sub,geometricBranch_double,geometricBranch_double,sub_self]

/-- Its class in H¹(F,E[2]), for the continuous Galois action. -/
def branchClass [Algebra.IsIntegral F L] {a t : F} (ha : a≠0) (ht : t≠0) {τ : L}
    (hτ : τ^2=algebraMap F L t) (r : BranchRoots (algebraMap F L a)) :
    HOneTwo (coboundary Gal(L/F) (Geometric a t L)) :=
  QuotientAddGroup.mk' _ (branchCocycle ha ht hτ r)

/-- The class of the root torsor is independent of both the initial
branch and the square root used to draw the quartic chart. -/
theorem branchClass_independent [Algebra.IsIntegral F L] {a t : F} (ha : a≠0) (ht : t≠0)
    {τ η : L} (hτ : τ^2=algebraMap F L t) (hη : η^2=algebraMap F L t)
    (r s : BranchRoots (algebraMap F L a)) : branchClass ha ht hτ r=branchClass ha ht hη s := by
  have he : branchCocycle ha ht hτ s=branchCocycle ha ht hη s := by
    apply Subtype.ext
    apply Subtype.ext
    funext σ
    exact geometricChart_difference_choice ha ht hτ hη (branch_onQuartic _ _ (conjBranch σ s)) (branch_onQuartic _ _ s)
  change QuotientAddGroup.mk' _ (branchCocycle ha ht hτ r) = QuotientAddGroup.mk' _ (branchCocycle ha ht hη s)
  rw [←he]
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  let P : GeometricTwoTorsion a t L := ⟨geometricBranch ha ht hτ r-geometricBranch ha ht hτ s,by
    change (2:ℕ) • (geometricBranch ha ht hτ r-geometricBranch ha ht hτ s)=0
    rw [nsmul_sub,geometricBranch_double,geometricBranch_double,sub_self]⟩
  refine ⟨P,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext σ
  change σ • (geometricBranch ha ht hτ r-geometricBranch ha ht hτ s) -
    (geometricBranch ha ht hτ r-geometricBranch ha ht hτ s) =
    (geometricBranch ha ht hτ (conjBranch σ r)-geometricBranch ha ht hτ r)-
    (geometricBranch ha ht hτ (conjBranch σ s)-geometricBranch ha ht hτ s)
  rw [geometricBranch_difference_conj]
  abel

/-- A rational affine point supplies an explicit coboundary for the
image of the branch class in H¹(F,E). -/
theorem branchCocycle_coboundary_of_affine [Algebra.IsIntegral F L] {a t : F} (ha : a≠0) (ht : t≠0)
    {τ : L} (hτ : τ^2=algebraMap F L t) (r : BranchRoots (algebraMap F L a))
    {z v : F} (h : OnQuartic a t z v) :
    (branchCocycle ha ht hτ r).val ∈ (coboundary Gal(L/F) (Geometric a t L)).range := by
  have hq : OnQuartic (algebraMap F L a) (algebraMap F L t) (algebraMap F L z) (algebraMap F L v) := by
    simpa only [OnQuartic,map_mul,map_add,map_pow] using congrArg (algebraMap F L) (show v^2=_ from h)
  refine ⟨geometricBranch ha ht hτ r-geometricChart ha ht hτ _ _ hq,?_⟩
  apply Subtype.ext
  funext σ
  change σ • (geometricChart ha ht hτ _ 0 _-geometricChart ha ht hτ _ _ hq)-_=
    geometricBranch ha ht hτ (conjBranch σ r)-geometricBranch ha ht hτ r
  rw [geometricChart_difference_conj]
  simp only [map_zero,σ.commutes,geometricBranch,conjBranch]
  abel

/-- In particular the covering lies in the local Kummer image wherever
its reciprocal affine equation has a rational point. -/
theorem branchClass_forget_eq_zero_of_affine [Algebra.IsIntegral F L] {a t : F} (ha : a≠0) (ht : t≠0)
    {τ : L} (hτ : τ^2=algebraMap F L t) (r : BranchRoots (algebraMap F L a))
    {z v : F} (h : OnQuartic a t z v) :
    forget (coboundary Gal(L/F) (Geometric a t L)) (branchClass ha ht hτ r)=0 := by
  change (QuotientAddGroup.mk' _ (branchCocycle ha ht hτ r).val)=0
  exact (QuotientAddGroup.eq_zero_iff _).mpr (branchCocycle_coboundary_of_affine ha ht hτ r h)

omit [CharP F 3] in
/-- Every geometric two-torsion point is uniquely represented as the
difference with a fixed branch root. -/
theorem geometricBranch_difference_surjective {a t : F} (ha : a≠0) (ht : t≠0) {τ : L}
    (hτ : τ^2=algebraMap F L t) (hq : (reciprocalPolynomial (algebraMap F L a)).Splits)
    (hc : (cubicResolvent (algebraMap F L a)).Splits) (r : BranchRoots (algebraMap F L a))
    (P : GeometricTwoTorsion a t L) :
    ∃ s, geometricBranch ha ht hτ s-geometricBranch ha ht hτ r=P.val := by
  let e := toGeometric (L:=L) a t
  have hP : (2:ℕ) • e.symm P.val=0 := by rw [←map_nsmul,show (2:ℕ) • P.val=0 from P.property,map_zero]
  let s := (branchTorsorEquiv ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 ht) hτ hq hc r).symm ⟨e.symm P.val,hP⟩
  have he := (branchTorsorEquiv ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 ht) hτ hq hc r).apply_symm_apply ⟨e.symm P.val,hP⟩
  change branchDifference _ _ hτ s r=⟨e.symm P.val,hP⟩ at he
  have hd : branchPoint _ _ hτ s-branchPoint _ _ hτ r=e.symm P.val := congrArg Subtype.val he
  refine ⟨s,?_⟩
  change e (branchPoint _ _ hτ s)-e (branchPoint _ _ hτ r)=P.val
  rw [←map_sub,hd,e.apply_symm_apply]

/-- A quartic without a rational branch root determines a nonzero class
of the two-torsion. The proof identifies a hypothetical coboundary with
a Galois-invariant branch of the original quartic. -/
theorem branchClass_ne_zero_of_no_root [Algebra.IsIntegral F L] [IsGalois F L]
    {a t : F} (ha : a≠0) (ht : t≠0) {τ : L} (hτ : τ^2=algebraMap F L t)
    (hq : (reciprocalPolynomial (algebraMap F L a)).Splits)
    (hc : (cubicResolvent (algebraMap F L a)).Splits)
    (hno : ¬∃ x : F, (reciprocalPolynomial a).IsRoot x) (r : BranchRoots (algebraMap F L a)) :
    branchClass ha ht hτ r≠0 := by
  intro hz
  obtain ⟨P,hP⟩ := (QuotientAddGroup.eq_zero_iff (branchCocycle ha ht hτ r)).mp hz
  obtain ⟨s,hs⟩ := geometricBranch_difference_surjective ha ht hτ hq hc r (-P)
  let Q := geometricBranch ha ht hτ
  have hp : P.val=Q r-Q s := by
    change Q s-Q r= -P.val at hs
    exact (by rw [←neg_sub (Q s) (Q r),hs,neg_neg])
  have hfixed (σ : Gal(L/F)) : σ s.val=s.val := by
    have h := congrFun (congrArg (fun c : torsionTwo (cocycles Gal(L/F) (Geometric a t L)) => c.val.val) hP) σ
    change σ • P.val-P.val=Q (conjBranch σ r)-Q r at h
    rw [hp,geometricBranch_difference_conj] at h
    have he : Q (conjBranch σ s)=Q s := by
      calc
        _ = Q s+(Q (conjBranch σ r)-Q r)-
          ((Q (conjBranch σ r)-Q (conjBranch σ s))-(Q r-Q s)) := by abel
        _ = _ := by rw [h]; abel
    exact congrArg Subtype.val (geometricBranch_injective ha ht hτ he)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed s.val).mpr hfixed
  refine hno ⟨x,?_⟩
  have hsr : s.val^4+s.val^3+algebraMap F L a=0 := by simpa [reciprocalPolynomial,IsRoot.def] using s.property
  have hxr : x^4+x^3+a=0 := (algebraMap F L).injective (by simpa only [map_add,map_pow,map_zero,hx] using hsr)
  simpa [reciprocalPolynomial,IsRoot.def] using hxr

/-- A square twist has a rational point at infinity in the reciprocal
coordinate. Its Galois action fixes the chart's square root. -/
theorem branchClass_forget_eq_zero_of_square [Algebra.IsIntegral F L] {a t : F} (ha : a≠0) (ht : t≠0)
    {τ : L} (hτ : τ^2=algebraMap F L t) (r : BranchRoots (algebraMap F L a)) (hs : IsSquare t) :
    forget (coboundary Gal(L/F) (Geometric a t L)) (branchClass ha ht hτ r)=0 := by
  obtain ⟨s,hs⟩ := hs
  have he : τ^2=(algebraMap F L s)^2 := by rw [hτ,hs,map_mul,pow_two]
  have hfix (σ : Gal(L/F)) : σ τ=τ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · rw [h,σ.commutes]
    · rw [h,map_neg,σ.commutes]
  change QuotientAddGroup.mk' _ (branchCocycle ha ht hτ r).val=0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨geometricBranch ha ht hτ r,?_⟩
  apply Subtype.ext
  funext σ
  change σ • geometricBranch ha ht hτ r-geometricBranch ha ht hτ r=
    geometricBranch ha ht hτ (conjBranch σ r)-geometricBranch ha ht hτ r
  apply congrArg (fun P => P-geometricBranch ha ht hτ r)
  change σ • geometricChart ha ht hτ r.val 0 _=geometricChart ha ht hτ (σ r.val) 0 _
  rw [geometricChart_conj]
  congr 2 <;> simp [hfix σ]

/-- Local solubility of the original quartic, including the case x=0,
makes the elliptic obstruction zero. -/
theorem branchClass_forget_eq_zero_of_original [Algebra.IsIntegral F L] {a t : F} (ha : a≠0) (ht : t≠0)
    {τ : L} (hτ : τ^2=algebraMap F L t) (r : BranchRoots (algebraMap F L a))
    {x y : F} (h : y^2=t*(a*x^4+x+1)) :
    forget (coboundary Gal(L/F) (Geometric a t L)) (branchClass ha ht hτ r)=0 := by
  by_cases hx : x=0
  · subst x
    apply branchClass_forget_eq_zero_of_square ha ht hτ r
    exact ⟨y,by simpa [pow_two] using h.symm⟩
  · apply branchClass_forget_eq_zero_of_affine ha ht hτ r (z:=1/x) (v:=y/x^2)
    unfold OnQuartic
    field_simp
    linear_combination h

end
end Fpt.CharThree
