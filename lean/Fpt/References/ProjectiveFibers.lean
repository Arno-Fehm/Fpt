import Fpt.References.ProjectiveLinePlaces
import Mathlib.Algebra.Polynomial.Reverse

/-! The elementary projective ramification bound in arbitrary coordinates.
A homogeneous fiber has degree d. The loss of degree on the affine chart is
precisely its multiplicity at the source point at infinity. -/
namespace Fpt.ProjectiveLine
open Polynomial
open scoped Classical
noncomputable section
variable {k : Type*} [Field k]

def projectiveFiber (A B : Polynomial k) (y : Option k) : Finset (Option k) :=
  let S := (fiberPolynomial A B y).roots.toFinset.image some
  if (fiberPolynomial A B y).natDegree < max A.natDegree B.natDegree then insert none S else S

def projectiveMultiplicity (A B : Polynomial k) (y : Option k) : Option k → ℕ
  | none => max A.natDegree B.natDegree - (fiberPolynomial A B y).natDegree
  | some t => (fiberPolynomial A B y).rootMultiplicity t

def projectiveSimplePreimages (A B : Polynomial k) (Y : Finset (Option k)) : Finset (Option k) :=
  Y.biUnion fun y => (projectiveFiber A B y).filter (fun t => projectiveMultiplicity A B y t=1)

def infinityImage (A B : Polynomial k) : Option k :=
  if B.natDegree<A.natDegree then none else some (A.coeff B.natDegree/B.leadingCoeff)

/-- The value of (A/B) in the projective coordinate k ∪ {∞}. -/
def projectiveMap (A B : Polynomial k) : Option k → Option k
  | none => infinityImage A B
  | some t => if B.eval t=0 then none else some (A.eval t/B.eval t)

/-- The fiber containing the source point at infinity has degree e<d on
the affine chart, and controls the complementary Wronskian degree. -/
theorem infinityImage_fiber {A B : Polynomial k} (hW : wronskian A B ≠ 0) :
    (fiberPolynomial A B (infinityImage A B)).natDegree < max A.natDegree B.natDegree ∧
      (wronskian A B).natDegree < max A.natDegree B.natDegree+(fiberPolynomial A B (infinityImage A B)).natDegree ∧
      ∀ y, y≠infinityImage A B → (fiberPolynomial A B y).natDegree=max A.natDegree B.natDegree := by
  by_cases hBA : B.natDegree < A.natDegree
  · rw [infinityImage,ite_eq_left hBA,max_eq_left hBA.le]
    refine ⟨hBA,wronskian_lt_degree_sum hW,?_⟩
    rintro (_|y) hy
    · exact (hy rfl).elim
    · exact natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le y B).trans_lt hBA)
  · have hAB := Nat.le_of_not_gt hBA
    rw [infinityImage,ite_eq_right hBA,max_eq_right hAB]
    have hB : B≠0 := fiber_nonzero hW none
    let y₀ := A.coeff B.natDegree / B.leadingCoeff
    let H := A-C y₀*B
    have hH : H≠0 := fiber_nonzero hW (some y₀)
    have hle : H.natDegree ≤ B.natDegree :=
      (natDegree_sub_le _ _).trans (max_le hAB (natDegree_C_mul_le _ _))
    have hcoeff : H.coeff B.natDegree=0 := by
      simp only [H,y₀,coeff_sub,coeff_C_mul,coeff_natDegree,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hB),sub_self]
    have hlt : H.natDegree < B.natDegree := by
      apply lt_of_le_of_ne hle
      intro he
      apply leadingCoeff_ne_zero.mpr hH
      rw [← coeff_natDegree,he,hcoeff]
    have hw := wronskian_lt_degree_sum (show wronskian H B ≠ 0 by
      rw [show wronskian H B=wronskian A B from wronskian_sub_const_mul ..]; exact hW)
    rw [show wronskian H B=wronskian A B from wronskian_sub_const_mul ..] at hw
    refine ⟨hlt,?_,?_⟩
    · change (wronskian A B).natDegree<B.natDegree+H.natDegree
      omega
    · rintro (_|y) hy
      · rfl
      · apply le_antisymm ((natDegree_sub_le _ _).trans (max_le hAB (natDegree_C_mul_le y B)))
        apply le_natDegree_of_ne_zero
        rw [coeff_sub,coeff_C_mul,coeff_natDegree,sub_ne_zero]
        exact fun he => hy (congrArg some ((eq_div_iff (leadingCoeff_ne_zero.mpr hB)).mpr he.symm))

theorem exceptional_projective_fiber {A B : Polynomial k} (hW : wronskian A B ≠ 0) :
    ∃ y₀ : Option k, (fiberPolynomial A B y₀).natDegree < max A.natDegree B.natDegree ∧
      (wronskian A B).natDegree < max A.natDegree B.natDegree+(fiberPolynomial A B y₀).natDegree ∧
      ∀ y, y≠y₀ → (fiberPolynomial A B y).natDegree=max A.natDegree B.natDegree :=
  ⟨infinityImage A B,infinityImage_fiber hW⟩

theorem mem_projectiveFiber_iff {A B : Polynomial k} (hc : IsCoprime A B) (hW : wronskian A B ≠ 0)
    (y t : Option k) : t∈projectiveFiber A B y ↔ projectiveMap A B t=y := by
  cases t with
  | none =>
    have h := infinityImage_fiber hW
    by_cases hy : y=infinityImage A B
    · subst y
      simp [projectiveFiber,projectiveMap,h.1]
    · simp [projectiveFiber,projectiveMap,h.2.2 y hy,Ne.symm hy]
  | some t =>
    have hf : some t ∈ projectiveFiber A B y ↔ (fiberPolynomial A B y).eval t=0 := by
      unfold projectiveFiber
      split_ifs <;> simp [mem_roots (fiber_nonzero hW y),IsRoot.def]
    rw [hf]
    by_cases hB : B.eval t=0
    · have hA : A.eval t≠0 := by
        intro hz
        obtain ⟨a,b,hab⟩ := hc
        have he := congrArg (Polynomial.eval t) hab
        simp [hB,hz] at he
      cases y <;> simp [projectiveMap,hB,hA,fiberPolynomial]
    · cases y <;> simp [projectiveMap,hB,fiberPolynomial,sub_eq_zero,div_eq_iff hB]

theorem mem_projectiveSimplePreimages_iff {A B : Polynomial k} (hc : IsCoprime A B)
    (hW : wronskian A B ≠ 0) (Y : Finset (Option k)) (t : Option k) :
    t∈projectiveSimplePreimages A B Y ↔ projectiveMap A B t∈Y ∧
      projectiveMultiplicity A B (projectiveMap A B t) t=1 := by
  simp only [projectiveSimplePreimages,Finset.mem_biUnion,Finset.mem_filter,mem_projectiveFiber_iff hc hW]
  constructor
  · rintro ⟨y,hy,rfl,hm⟩
    exact ⟨hy,hm⟩
  · rintro ⟨hy,hm⟩
    exact ⟨_,hy,rfl,hm⟩

theorem projectiveFiber_sum (A B : Polynomial k) (y : Option k) (f : Option k → ℕ) :
    ∑ t ∈ projectiveFiber A B y, f t =
      (∑ t ∈ (fiberPolynomial A B y).roots.toFinset, f (some t)) +
      if (fiberPolynomial A B y).natDegree<max A.natDegree B.natDegree then f none else 0 := by
  unfold projectiveFiber
  split_ifs
  · rw [Finset.sum_insert (by simp),Finset.sum_image (by intro a _ b _ e; exact Option.some.inj e)]
    exact Nat.add_comm _ _
  · rw [Finset.sum_image (by intro a _ b _ e; exact Option.some.inj e),add_zero]

theorem affineFiberDegree_le (A B : Polynomial k) (y : Option k) :
    (fiberPolynomial A B y).natDegree≤max A.natDegree B.natDegree := by
  cases y with
  | none => exact le_max_right _ _
  | some y => exact (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_C_mul_le _ _))

/-- The local equation of the degree-d homogeneous fiber in the coordinate
w=1/t is the reversed coefficient polynomial reflect d F. Its actual root
multiplicity at w=0 equals the degree deficit used for projective infinity. -/
theorem infinityChart_rootMultiplicity {f : Polynomial k} (hf : f≠0) {d : ℕ} (hd : f.natDegree≤d) :
    (f.reflect d).rootMultiplicity 0=d-f.natDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_reflect,revAt_le (Nat.sub_le ..),Nat.sub_sub_self hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  · apply le_natTrailingDegree (reflect_eq_zero_iff.not.mpr hf)
    intro i hi
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem infinity_multiplicity_eq_local_order {A B : Polynomial k} (hW : wronskian A B≠0)
    (y : Option k) : projectiveMultiplicity A B y none =
    ((fiberPolynomial A B y).reflect (max A.natDegree B.natDegree)).rootMultiplicity 0 :=
  (infinityChart_rootMultiplicity (fiber_nonzero hW y) (affineFiberDegree_le A B y)).symm

theorem projectiveFiber_degree [IsAlgClosed k] (A B : Polynomial k) (y : Option k) :
    ∑ t ∈ projectiveFiber A B y, projectiveMultiplicity A B y t = max A.natDegree B.natDegree := by
  have hle := affineFiberDegree_le A B y
  rw [projectiveFiber_sum]
  simp only [projectiveMultiplicity,← count_roots,Multiset.toFinset_sum_count_eq,IsAlgClosed.card_roots_eq_natDegree]
  split <;> omega

/-- Ramification indices in any disjoint finite collection of fibers satisfy
the genus-zero ramification inequality, including source infinity. -/
theorem projective_ramification_bound {A B : Polynomial k} (hc : IsCoprime A B)
    (hW : wronskian A B ≠ 0) (Y : Finset (Option k)) :
    ∑ z ∈ Y.sigma (projectiveFiber A B), (projectiveMultiplicity A B z.1 z.2-1) ≤
      2*(max A.natDegree B.natDegree-1) := by
  let d := max A.natDegree B.natDegree
  let W := wronskian A B
  let T := fun y => (fiberPolynomial A B y).roots.toFinset
  obtain ⟨y₀,hlt,hw,hrest⟩ := exceptional_projective_fiber hW
  let e := (fiberPolynomial A B y₀).natDegree
  have ha : (∑ y ∈ Y,∑ t ∈ T y, ((fiberPolynomial A B y).rootMultiplicity t-1)) ≤ W.natDegree := calc
    _ ≤ ∑ y ∈ Y,∑ t ∈ T y, W.rootMultiplicity t :=
      Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun t _ => multiplicity_excess_le hW y t))
    _ = ∑ t ∈ Y.biUnion T, W.rootMultiplicity t :=
      (Finset.sum_biUnion (fun y _ z _ hyz => fiber_roots_disjoint hc hW hyz)).symm
    _ ≤ _ := sum_rootMultiplicity_le W _
  have hinf (y : Option k) :
      (if (fiberPolynomial A B y).natDegree<d then d-(fiberPolynomial A B y).natDegree-1 else 0)
        = if y=y₀ then d-e-1 else 0 := by
    by_cases hy : y=y₀
    · subst y
      simp [e,d,hlt]
    · simp [hrest y hy,hy,d]
  have hi : (∑ y ∈ Y, if y=y₀ then d-e-1 else 0) ≤ d-e-1 := by
    rw [Finset.sum_ite_eq']
    split <;> omega
  rw [Finset.sum_sigma]
  simp_rw [projectiveFiber_sum]
  simp only [projectiveMultiplicity,Finset.sum_add_distrib]
  change (∑ y ∈ Y,∑ t ∈ T y, ((fiberPolynomial A B y).rootMultiplicity t-1))+
    (∑ y ∈ Y, if (fiberPolynomial A B y).natDegree<d then d-(fiberPolynomial A B y).natDegree-1 else 0) ≤ 2*(d-1)
  simp_rw [hinf]
  change W.natDegree<d+e at hw
  change e<d at hlt
  omega

theorem projectiveFiber_disjoint {A B : Polynomial k} (hc : IsCoprime A B)
    (hW : wronskian A B ≠ 0) {y z : Option k} (hyz : y≠z) :
    Disjoint (projectiveFiber A B y) (projectiveFiber A B z) := by
  rw [Finset.disjoint_left]
  intro t ht hs
  exact hyz (((mem_projectiveFiber_iff hc hW y t).mp ht).symm.trans
    ((mem_projectiveFiber_iff hc hW z t).mp hs))

/-- Lemma 2.1, with the exact +4 and no restriction on the image of
infinity or on membership of infinity in the target set. The cardinality
counts source points themselves. -/
theorem projective_unramified_fiber_bound [IsAlgClosed k] {A B : Polynomial k}
    (hc : IsCoprime A B) (hW : wronskian A B ≠ 0) (Y : Finset (Option k)) :
    Y.card*max A.natDegree B.natDegree+4 ≤ (projectiveSimplePreimages A B Y).card+
      4*max A.natDegree B.natDegree := by
  obtain ⟨_,hlt,_,_⟩ := exceptional_projective_fiber hW
  have h := simple_count (Y.sigma (projectiveFiber A B)) (fun z => projectiveMultiplicity A B z.1 z.2)
    (m := Y.card) (d := max A.natDegree B.natDegree) (by omega)
    (by rw [Finset.sum_sigma]; simp [projectiveFiber_degree])
    (projective_ramification_bound hc hW Y)
  have dis : Set.PairwiseDisjoint (↑Y) (fun y =>
      (projectiveFiber A B y).filter (fun t => projectiveMultiplicity A B y t=1)) :=
    fun y _ z _ hyz => (projectiveFiber_disjoint hc hW hyz).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simpa only [projectiveSimplePreimages,Finset.card_biUnion dis,Finset.filter_sigma,Finset.card_sigma] using h

/-- A map originally presented over k is counted on geometric source
points after extending its coefficients to an algebraically closed field. -/
theorem geometric_unramified_fiber_bound {K : Type*} [Field K] [IsAlgClosed K] (i : k →+* K)
    {A B : Polynomial k} (hc : IsCoprime A B) (hW : wronskian A B ≠ 0) (Y : Finset (Option K)) :
    Y.card*max A.natDegree B.natDegree+4 ≤
      (projectiveSimplePreimages (A.map i) (B.map i) Y).card+4*max A.natDegree B.natDegree := by
  have hw : wronskian (A.map i) (B.map i)=(wronskian A B).map i := by
    simp only [wronskian,derivative_map,Polynomial.map_sub,Polynomial.map_mul]
  simpa only [natDegree_map] using projective_unramified_fiber_bound (A := A.map i) (B := B.map i)
    (hc.map (Polynomial.mapRingHom i)) (hw ▸ Polynomial.map_ne_zero hW) Y

theorem ratFunc_unramified_fiber_bound {p : ℕ} [Fact p.Prime] [CharP k p] [Finite k]
    (u : RatFunc k) (hu : ¬Fpt.HasRootAtDepth p u 1) (Y : Finset (Option (AlgebraicClosure k))) :
    Y.card*Fpt.height u+4 ≤ (projectiveSimplePreimages (u.num.map (algebraMap k (AlgebraicClosure k)))
      (u.denom.map (algebraMap k (AlgebraicClosure k))) Y).card+4*Fpt.height u :=
  geometric_unramified_fiber_bound _ u.isCoprime_num_denom
    (Fpt.wronskian_ne_zero_of_no_pth_root (p := p) (fun t he => hu ⟨t,by simpa using he⟩)) Y

end
end Fpt.ProjectiveLine
