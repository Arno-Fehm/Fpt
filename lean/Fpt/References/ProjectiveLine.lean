import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The genus-zero ramification count used in Section 2. For a rational map
A/B, the Wronskian A'B−AB' bounds the excess multiplicity of every finite
source point. The degree estimate also accounts for the source point at
infinity. Wild ramification in positive characteristic causes no change to
the upper bound. -/
namespace Fpt.ProjectiveLine
open Polynomial
open scoped BigOperators
open scoped Classical
noncomputable section

variable {k : Type*} [Field k]

def wronskian (A B : Polynomial k) := A.derivative * B - A * B.derivative

/-- The affine part of the projective fiber. The value none denotes infinity. -/
def fiberPolynomial (A B : Polynomial k) : Option k → Polynomial k
  | none => B
  | some y => A - C y * B

theorem wronskian_sub_const_mul (A B : Polynomial k) (y : k) :
    wronskian (A-C y*B) B = wronskian A B := by
  simp [wronskian, derivative_mul]
  ring

theorem multiplicity_excess_le {A B : Polynomial k} (h : wronskian A B ≠ 0)
    (y : Option k) (t : k) :
    (fiberPolynomial A B y).rootMultiplicity t - 1 ≤ (wronskian A B).rootMultiplicity t := by
  rw [le_rootMultiplicity_iff h]
  let H := fiberPolynomial A B y
  let L := (X-C t)^(H.rootMultiplicity t - 1)
  have hD : L ∣ H.derivative := pow_sub_one_dvd_derivative_of_pow_dvd (H.pow_rootMultiplicity_dvd t)
  have hH : L ∣ H := (pow_dvd_pow _ (Nat.sub_le _ _)).trans (H.pow_rootMultiplicity_dvd t)
  cases y with
  | none =>
    exact dvd_sub (dvd_mul_of_dvd_right hH _) (dvd_mul_of_dvd_right hD _)
  | some y =>
    rw [← wronskian_sub_const_mul A B y]
    exact dvd_sub (dvd_mul_of_dvd_left hD _) (dvd_mul_of_dvd_left hH _)

/-- With the target coordinate chosen so that the image of infinity is 0,
the degree of the numerator is strictly smaller than that of the denominator. -/
theorem wronskian_degree {A B : Polynomial k} (h : A.natDegree < B.natDegree) :
    (wronskian A B).natDegree < A.natDegree + B.natDegree := by
  apply (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · by_cases hA : A.natDegree = 0
    · simp [derivative_of_natDegree_zero hA, hA]
      omega
    · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_right (natDegree_derivative_lt hA) _)
  · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_left (natDegree_derivative_lt (by omega)) _)

theorem fiber_degree {A B : Polynomial k} (h : A.natDegree < B.natDegree) (y : Option k) :
    (fiberPolynomial A B y).natDegree = if y = some 0 then A.natDegree else B.natDegree := by
  classical
  cases y with
  | none => simp [fiberPolynomial]
  | some c =>
    by_cases hc : c = 0
    · simp [hc, fiberPolynomial]
    · simp only [fiberPolynomial, Option.some.injEq, hc, ite_false]
      rw [natDegree_sub_eq_right_of_natDegree_lt (by simpa [natDegree_C_mul hc] using h),
        natDegree_C_mul hc]

theorem fiber_nonzero {A B : Polynomial k} (hW : wronskian A B ≠ 0) (y : Option k) :
    fiberPolynomial A B y ≠ 0 := by
  intro h
  apply hW
  cases y with
  | none =>
    change B = 0 at h
    simp [h, wronskian]
  | some c =>
    rw [← wronskian_sub_const_mul A B c]
    change A - C c * B = 0 at h
    simp [h, wronskian]

/-- Separate source points in different affine fibers using a Bezout identity. -/
theorem fiber_roots_disjoint {A B : Polynomial k} (hc : IsCoprime A B) (hW : wronskian A B ≠ 0)
    {y z : Option k} (hne : y ≠ z) :
    Disjoint (fiberPolynomial A B y).roots.toFinset (fiberPolynomial A B z).roots.toFinset := by
  classical
  rw [Finset.disjoint_left]
  intro t hy hz
  have ry := (mem_roots (fiber_nonzero hW y)).mp (Multiset.mem_toFinset.mp hy)
  have rz := (mem_roots (fiber_nonzero hW z)).mp (Multiset.mem_toFinset.mp hz)
  have noCommon (h₁ : A.eval t = 0) (h₂ : B.eval t = 0) : False := by
    obtain ⟨a,b,hab⟩ := hc
    have h := congrArg (Polynomial.eval t) hab
    simp [h₁, h₂] at h
  cases y <;> cases z
  · exact hne rfl
  · simp only [fiberPolynomial, IsRoot.def, eval_sub, eval_mul, eval_C] at ry rz
    exact noCommon (by simpa [ry] using rz) ry
  · simp only [fiberPolynomial, IsRoot.def, eval_sub, eval_mul, eval_C] at ry rz
    exact noCommon (by simpa [rz] using ry) rz
  · rename_i c d
    simp only [fiberPolynomial, IsRoot.def, eval_sub, eval_mul, eval_C, sub_eq_zero] at ry rz
    have hb : B.eval t ≠ 0 := fun hb => noCommon (by simp [ry, hb]) hb
    exact hne (congrArg some (mul_right_cancel₀ hb (ry.symm.trans rz)))

/-- Finite-set form of the passage from ramification to simple fibers. -/
theorem simple_count {ι : Type*} (S : Finset ι) (e : ι → ℕ) {m d : ℕ} (hd : 0 < d)
    (hdeg : ∑ t ∈ S, e t = m*d)
    (hram : ∑ t ∈ S, (e t-1) ≤ 2*(d-1)) :
    m*d+4 ≤ (S.filter (fun t => e t = 1)).card + 4*d := by
  classical
  have hpt (t : ι) : e t ≤ (if e t = 1 then 1 else 0) + 2*(e t-1) := by
    split <;> omega
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ S) => hpt t)
  rw [hdeg, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_boole] at hsum
  simp only [Nat.cast_id] at hsum
  omega

theorem sum_rootMultiplicity_le (A : Polynomial k) (S : Finset k) :
    ∑ t ∈ S, A.rootMultiplicity t ≤ A.natDegree := by
  classical
  simp only [← count_roots]
  calc
    ∑ t ∈ S, A.roots.count t ≤ ∑ t ∈ S ∪ A.roots.toFinset, A.roots.count t :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)
    _ = A.roots.card := Multiset.sum_count_eq_card (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ A.natDegree := A.card_roots'

def fiberPoints (A B : Polynomial k) (y : Option k) : Finset (Option k) :=
  let affine := (fiberPolynomial A B y).roots.toFinset.image some
  if y = some 0 then insert none affine else affine

def fiberMultiplicity (A B : Polynomial k) (y : Option k) : Option k → ℕ
  | none => B.natDegree - A.natDegree
  | some t => (fiberPolynomial A B y).rootMultiplicity t

theorem sum_fiberPoints (A B : Polynomial k) (y : Option k) (f : Option k → ℕ) :
    ∑ t ∈ fiberPoints A B y, f t =
      (∑ t ∈ (fiberPolynomial A B y).roots.toFinset, f (some t)) +
        if y = some 0 then f none else 0 := by
  classical
  unfold fiberPoints
  split_ifs with h
  · rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a ha b hb hab; exact Option.some.inj hab)]
    exact Nat.add_comm _ _
  · rw [Finset.sum_image (by intro a ha b hb hab; exact Option.some.inj hab), add_zero]

theorem sum_fiberMultiplicity [IsAlgClosed k] {A B : Polynomial k}
    (hd : A.natDegree < B.natDegree) (y : Option k) :
    ∑ t ∈ fiberPoints A B y, fiberMultiplicity A B y t = B.natDegree := by
  classical
  rw [sum_fiberPoints]
  simp only [fiberMultiplicity, ← count_roots, Multiset.toFinset_sum_count_eq,
    IsAlgClosed.card_roots_eq_natDegree, fiber_degree hd]
  split <;> omega

/-- The ramification inequality on the projective line. This proof works in
arbitrary characteristic and counts excess ramification with multiplicity. -/
theorem ramification_bound {A B : Polynomial k} (hc : IsCoprime A B)
    (hW : wronskian A B ≠ 0) (hd : A.natDegree < B.natDegree) (Y : Finset (Option k)) :
    ∑ z ∈ Y.sigma (fiberPoints A B), (fiberMultiplicity A B z.1 z.2 - 1) ≤
      2 * (B.natDegree-1) := by
  classical
  let T := fun y => (fiberPolynomial A B y).roots.toFinset
  let W := wronskian A B
  have h₁ : (∑ y ∈ Y, ∑ t ∈ T y, ((fiberPolynomial A B y).rootMultiplicity t-1)) ≤ W.natDegree := by
    calc
      _ ≤ ∑ y ∈ Y, ∑ t ∈ T y, W.rootMultiplicity t :=
        Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun t _ => multiplicity_excess_le hW y t))
      _ = ∑ t ∈ Y.biUnion T, W.rootMultiplicity t :=
        (Finset.sum_biUnion (fun y _ z _ hne => fiber_roots_disjoint hc hW hne)).symm
      _ ≤ W.natDegree := sum_rootMultiplicity_le _ _
  have h₂ : (∑ y ∈ Y, if y = some 0 then B.natDegree - A.natDegree - 1 else 0) ≤
      B.natDegree - A.natDegree - 1 := by
    simp only [Finset.sum_ite_eq']
    split <;> omega
  have hw : W.natDegree < A.natDegree+B.natDegree := wronskian_degree hd
  rw [Finset.sum_sigma]
  simp_rw [sum_fiberPoints]
  simp only [fiberMultiplicity, Finset.sum_add_distrib]
  change (∑ y ∈ Y, ∑ t ∈ T y, ((fiberPolynomial A B y).rootMultiplicity t-1)) +
    (∑ y ∈ Y, if y = some 0 then B.natDegree-A.natDegree-1 else 0) ≤ _
  omega

/-- Lemma 2.1 in a target coordinate sending the value at infinity to zero.
The sigma type records both the target point and its preimage. Distinct
fibers are disjoint, so each source point contributes once. -/
theorem unramified_fiber_bound [IsAlgClosed k] {A B : Polynomial k} (hc : IsCoprime A B)
    (hW : wronskian A B ≠ 0) (hd : A.natDegree < B.natDegree) (Y : Finset (Option k)) :
    Y.card * B.natDegree + 4 ≤
      ((Y.sigma (fiberPoints A B)).filter (fun z => fiberMultiplicity A B z.1 z.2 = 1)).card +
        4*B.natDegree := by
  apply simple_count _ _ (by omega) _ (ramification_bound hc hW hd Y)
  rw [Finset.sum_sigma]
  simp only [sum_fiberMultiplicity hd, Finset.sum_const, smul_eq_mul]

theorem exists_simple_preimage [IsAlgClosed k] {A B : Polynomial k} (hc : IsCoprime A B)
    (hW : wronskian A B ≠ 0) (hd : A.natDegree < B.natDegree)
    (Y : Finset (Option k)) (hY : 4 ≤ Y.card) :
    ∃ y ∈ Y, ∃ t ∈ fiberPoints A B y, fiberMultiplicity A B y t = 1 := by
  have h := unramified_fiber_bound hc hW hd Y
  have hmd := Nat.mul_le_mul_right B.natDegree hY
  obtain ⟨⟨y,t⟩, hm⟩ := Finset.card_pos.mp (by omega :
    0 < ((Y.sigma (fiberPoints A B)).filter (fun z => fiberMultiplicity A B z.1 z.2 = 1)).card)
  simp only [Finset.mem_filter, Finset.mem_sigma] at hm
  exact ⟨y,hm.1.1,t,hm.1.2,hm.2⟩

theorem exists_affine_simple_of_degree_sum [IsAlgClosed k] {A B : Polynomial k}
    (hc : IsCoprime A B) (hW : wronskian A B ≠ 0) (Y : Finset k)
    (hdeg : 2*(wronskian A B).natDegree < ∑ y ∈ Y, (A-C y*B).natDegree) :
    ∃ y ∈ Y, ∃ t : k, (A-C y*B).rootMultiplicity t = 1 := by
  classical
  by_contra! hno
  let T := fun y => (A-C y*B).roots.toFinset
  let W := wronskian A B
  have hsum : (∑ y ∈ Y, (A-C y*B).natDegree) ≤ 2*W.natDegree := by
    calc
      _ = ∑ y ∈ Y, ∑ t ∈ T y, (A-C y*B).rootMultiplicity t := by
        simp [T, ← count_roots, IsAlgClosed.card_roots_eq_natDegree]
      _ ≤ ∑ y ∈ Y, ∑ t ∈ T y, 2*W.rootMultiplicity t := by
        apply Finset.sum_le_sum
        intro y hy
        apply Finset.sum_le_sum
        intro t ht
        have hb : (A-C y*B).rootMultiplicity t-1 ≤ W.rootMultiplicity t :=
          multiplicity_excess_le hW (some y) t
        have hn := hno y hy t
        omega
      _ = 2*∑ t ∈ Y.biUnion T, W.rootMultiplicity t := by
        have hdis : Set.PairwiseDisjoint (↑Y) T := fun y hy z hz hne =>
          fiber_roots_disjoint hc hW (y := some y) (z := some z) (fun he => hne (Option.some.inj he))
        rw [Finset.sum_biUnion hdis, Finset.mul_sum]
        simp only [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_rootMultiplicity_le _ _)
  exact (Nat.not_lt_of_ge hsum) hdeg

/-- With arbitrary source and target coordinates, at most one finite target
value has a fiber polynomial of degree less than the projective degree. -/
theorem exists_exceptional_value {A B : Polynomial k} (hB : B ≠ 0) :
    ∃ y₀ : k, ∀ y : k, y ≠ y₀ → (A-C y*B).natDegree = max A.natDegree B.natDegree := by
  by_cases hBA : B.natDegree < A.natDegree
  · refine ⟨0, fun y hy => ?_⟩
    rw [max_eq_left hBA.le]
    exact natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le y B).trans_lt hBA)
  · have hAB := Nat.le_of_not_gt hBA
    refine ⟨A.coeff B.natDegree / B.leadingCoeff, fun y hy => ?_⟩
    rw [max_eq_right hAB]
    apply le_antisymm ((natDegree_sub_le _ _).trans (max_le hAB (natDegree_C_mul_le _ _)))
    apply le_natDegree_of_ne_zero
    rw [coeff_sub, coeff_C_mul, coeff_natDegree, sub_ne_zero]
    exact fun he => hy ((eq_div_iff (leadingCoeff_ne_zero.mpr hB)).mpr he.symm)

theorem exists_affine_simple [IsAlgClosed k] {A B : Polynomial k} (hc : IsCoprime A B)
    (hW : wronskian A B ≠ 0) (Y : Finset k) (hY : 5 ≤ Y.card) :
    ∃ y ∈ Y, ∃ t : k, (A-C y*B).rootMultiplicity t = 1 := by
  classical
  apply exists_affine_simple_of_degree_sum hc hW Y
  have hB : B ≠ 0 := by rintro rfl; simp [wronskian] at hW
  let d := max A.natDegree B.natDegree
  obtain ⟨y₀, he⟩ := exists_exceptional_value (A := A) hB
  have hdeg : 4*d ≤ ∑ y ∈ Y, (A-C y*B).natDegree := by
    calc
      _ ≤ (Y.erase y₀).card*d := Nat.mul_le_mul_right _ (by
        by_cases hy : y₀ ∈ Y <;> simp [Finset.card_erase_of_mem, hy] <;> omega)
      _ = ∑ y ∈ Y.erase y₀, (A-C y*B).natDegree := by
        exact (Finset.sum_const_nat (m := d) (s := Y.erase y₀) (fun y hy => he y (Finset.ne_of_mem_erase hy))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; omega)
  have hn : Polynomial.wronskian A B = -wronskian A B := by simp [Polynomial.wronskian, wronskian]
  have hne : Polynomial.wronskian A B ≠ 0 := by rw [hn]; exact neg_ne_zero.mpr hW
  have hw := Polynomial.natDegree_wronskian_lt_add hne
  rw [hn, natDegree_neg] at hw
  have ha : A.natDegree ≤ d := Nat.le_max_left _ _
  have hb : B.natDegree ≤ d := Nat.le_max_right _ _
  omega

theorem finiteFiberDegree_lower {A B : Polynomial k} (hB : B ≠ 0) (Y : Finset k) :
    (Y.card-1)*(max A.natDegree B.natDegree) ≤ ∑ y ∈ Y, (A-C y*B).natDegree := by
  classical
  let d := max A.natDegree B.natDegree
  obtain ⟨y₀, he⟩ := exists_exceptional_value (A := A) hB
  calc
    _ ≤ (Y.erase y₀).card*d := Nat.mul_le_mul_right _ (by
      by_cases hy : y₀ ∈ Y <;> simp [Finset.card_erase_of_mem, hy])
    _ = ∑ y ∈ Y.erase y₀, (A-C y*B).natDegree :=
      (Finset.sum_const_nat (m := d) (s := Y.erase y₀) (fun y hy => he y (Finset.ne_of_mem_erase hy))).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; omega)

theorem affineWronskian_degree {A B : Polynomial k} (hW : wronskian A B ≠ 0) :
    (wronskian A B).natDegree < 2*max A.natDegree B.natDegree := by
  have hn : Polynomial.wronskian A B = -wronskian A B := by simp [Polynomial.wronskian, wronskian]
  have hne : Polynomial.wronskian A B ≠ 0 := by rw [hn]; exact neg_ne_zero.mpr hW
  have hw := Polynomial.natDegree_wronskian_lt_add hne
  rw [hn,natDegree_neg] at hw
  omega

/-- A simple finite preimage can also be required to avoid a prescribed
polynomial, with a loss at most its degree. -/
theorem exists_affine_simple_outside [IsAlgClosed k] {A B S : Polynomial k} (hc : IsCoprime A B)
    (hW : wronskian A B ≠ 0) (hS : S ≠ 0) (Y : Finset k)
    (hdeg : S.natDegree + 2*(wronskian A B).natDegree <
      (Y.card-1)*max A.natDegree B.natDegree) :
    ∃ y ∈ Y, ∃ t : k, (A-C y*B).rootMultiplicity t = 1 ∧ S.eval t ≠ 0 := by
  classical
  by_contra! hno
  let W := wronskian A B
  let T := fun y => (A-C y*B).roots.toFinset
  have hB : B ≠ 0 := by rintro rfl; simp [wronskian] at hW
  apply (Nat.not_lt_of_ge (finiteFiberDegree_lower (A := A) hB Y)) (lt_of_le_of_lt ?_ hdeg)
  calc
    _ = ∑ y ∈ Y, ∑ t ∈ T y, (A-C y*B).rootMultiplicity t := by
      simp [T, ← count_roots, IsAlgClosed.card_roots_eq_natDegree]
    _ ≤ ∑ y ∈ Y, ∑ t ∈ T y, (S.rootMultiplicity t + 2*W.rootMultiplicity t) := by
      apply Finset.sum_le_sum
      intro y hy
      apply Finset.sum_le_sum
      intro t ht
      have hb : (A-C y*B).rootMultiplicity t-1 ≤ W.rootMultiplicity t :=
        multiplicity_excess_le hW (some y) t
      by_cases hsimp : (A-C y*B).rootMultiplicity t = 1
      · have hspos := (rootMultiplicity_pos hS).mpr (hno y hy t hsimp)
        omega
      · omega
    _ = ∑ t ∈ Y.biUnion T, (S.rootMultiplicity t + 2*W.rootMultiplicity t) :=
      (Finset.sum_biUnion (fun y _ z _ hne =>
        fiber_roots_disjoint hc hW (y := some y) (z := some z) (fun he => hne (Option.some.inj he)))).symm
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      exact Nat.add_le_add (sum_rootMultiplicity_le S _) (Nat.mul_le_mul_left _ (sum_rootMultiplicity_le W _))

def affineSimplePreimages (A B : Polynomial k) (Y : Finset k) : Finset k :=
  Y.biUnion fun y => (A-C y*B).roots.toFinset.filter (fun t => (A-C y*B).rootMultiplicity t = 1)

theorem sum_degree_le_simple_add {A B : Polynomial k} [IsAlgClosed k]
    (hc : IsCoprime A B) (hW : wronskian A B ≠ 0) (Y : Finset k) :
    (∑ y ∈ Y, (A-C y*B).natDegree) ≤ (affineSimplePreimages A B Y).card +
      2*(wronskian A B).natDegree := by
  classical
  let W := wronskian A B
  let T := fun y => (A-C y*B).roots.toFinset
  let U := fun y => (T y).filter (fun t => (A-C y*B).rootMultiplicity t = 1)
  have hT : Set.PairwiseDisjoint (↑Y) T := fun y _ z _ hyz =>
    fiber_roots_disjoint hc hW (y := some y) (z := some z) (fun e => hyz (Option.some.inj e))
  have hU : Set.PairwiseDisjoint (↑Y) U := fun y hy z hz h =>
    (hT hy hz h).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hper (y : k) : (A-C y*B).natDegree ≤ (U y).card + 2*(∑ t ∈ T y, W.rootMultiplicity t) := by
    calc
      _ = ∑ t ∈ T y, (A-C y*B).rootMultiplicity t := by
        simp [T,← count_roots,IsAlgClosed.card_roots_eq_natDegree]
      _ ≤ ∑ t ∈ T y, ((if (A-C y*B).rootMultiplicity t = 1 then 1 else 0)+2*W.rootMultiplicity t) := by
        apply Finset.sum_le_sum
        intro t ht
        have h : (A-C y*B).rootMultiplicity t-1 ≤ W.rootMultiplicity t :=
          multiplicity_excess_le hW (some y) t
        split <;> omega
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp [U]
  calc
    _ ≤ ∑ y ∈ Y, ((U y).card + 2*(∑ t ∈ T y, W.rootMultiplicity t)) := Finset.sum_le_sum (fun y _ => hper y)
    _ = (affineSimplePreimages A B Y).card + 2*(∑ t ∈ Y.biUnion T, W.rootMultiplicity t) := by
      change _ = (Y.biUnion U).card + _
      rw [Finset.card_biUnion hU, Finset.sum_biUnion hT, Finset.sum_add_distrib,← Finset.mul_sum]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_rootMultiplicity_le _ _)) _

omit [Field k] in
private theorem exceptional_fiber_sum {d e : ℕ} {y₀ : k} {f : k → ℕ} (he : f y₀ = e)
    (hle : e ≤ d) (hf : ∀ y, y ≠ y₀ → f y = d) (Y : Finset k) :
    Y.card*d+e ≤ (∑ y ∈ Y, f y)+d := by
  classical
  by_cases hy : y₀ ∈ Y
  · have ha := Finset.sum_erase_add Y f hy
    have hb := Finset.sum_const_nat (m := d) (s := Y.erase y₀)
      (fun y h => hf y (Finset.ne_of_mem_erase h))
    rw [hb,he] at ha
    have hcard := Finset.card_erase_add_one hy
    rw [← hcard, Nat.add_mul,one_mul,← ha]
    omega
  · have h := Finset.sum_const_nat (s := Y) (m := d) (fun y h => hf y (by rintro rfl; exact hy h))
    rw [h]
    omega

theorem wronskian_lt_degree_sum {A B : Polynomial k} (hW : wronskian A B ≠ 0) :
    (wronskian A B).natDegree < A.natDegree+B.natDegree := by
  have hn : Polynomial.wronskian A B = -wronskian A B := by simp [Polynomial.wronskian,wronskian]
  have hne : Polynomial.wronskian A B ≠ 0 := by rw [hn]; exact neg_ne_zero.mpr hW
  simpa [hn] using Polynomial.natDegree_wronskian_lt_add hne

/-- The exact projective lower bound loses at most the one omitted source
point at infinity. The target values may be any finite subset of the affine
line and the rational map is in arbitrary coordinates. -/
theorem affineSimplePreimages_bound [IsAlgClosed k] {A B : Polynomial k}
    (hc : IsCoprime A B) (hW : wronskian A B ≠ 0) (Y : Finset k) :
    Y.card * max A.natDegree B.natDegree + 3 ≤ (affineSimplePreimages A B Y).card +
      4*max A.natDegree B.natDegree := by
  have hS := sum_degree_le_simple_add hc hW Y
  by_cases hBA : B.natDegree < A.natDegree
  · rw [max_eq_left hBA.le]
    have hdeg := Finset.sum_const_nat (m := A.natDegree) (s := Y) (fun y _ =>
      natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le y B).trans_lt hBA))
    rw [hdeg] at hS
    have hWdeg := wronskian_lt_degree_sum hW
    omega
  · have hAB := Nat.le_of_not_gt hBA
    rw [max_eq_right hAB]
    have hB : B ≠ 0 := by rintro rfl; simp [wronskian] at hW
    let y₀ := A.coeff B.natDegree / B.leadingCoeff
    let H := A-C y₀*B
    have hW' : wronskian H B ≠ 0 := by simpa only [H, wronskian_sub_const_mul] using hW
    have hh : H ≠ 0 := fiber_nonzero hW (some y₀)
    have hle : H.natDegree ≤ B.natDegree :=
      (natDegree_sub_le _ _).trans (max_le hAB (natDegree_C_mul_le _ _))
    have hcoeff : H.coeff B.natDegree = 0 := by
      dsimp only [H,y₀]
      rw [coeff_sub,coeff_C_mul,coeff_natDegree,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hB),sub_self]
    have hlt : H.natDegree < B.natDegree := by
      apply lt_of_le_of_ne hle
      intro he
      apply (leadingCoeff_ne_zero.mpr hh)
      rw [← coeff_natDegree,he,hcoeff]
    have hdeg := exceptional_fiber_sum (y₀ := y₀) (f := fun y => (A-C y*B).natDegree)
      (show (A-C y₀*B).natDegree = H.natDegree from rfl) hle (fun y hy => by
        apply le_antisymm ((natDegree_sub_le _ _).trans (max_le hAB (natDegree_C_mul_le y B)))
        apply le_natDegree_of_ne_zero
        rw [coeff_sub,coeff_C_mul,coeff_natDegree,sub_ne_zero]
        exact fun he => hy ((eq_div_iff (leadingCoeff_ne_zero.mpr hB)).mpr he.symm)) Y
    have hWdeg := wronskian_lt_degree_sum hW'
    rw [show wronskian H B = wronskian A B from wronskian_sub_const_mul _ _ _] at hWdeg
    omega

end
end Fpt.ProjectiveLine
