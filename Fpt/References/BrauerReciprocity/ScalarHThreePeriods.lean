import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Ring.Periodic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-! # The difference operator on periodic sequences

A sequence of period (n) is a difference of sequences of period (n) if its
sum over one period vanishes. On passing to all periods, the only obstruction
is the rationalized period sum. -/

open Function Finset

namespace Fpt.BrauerReciprocity

variable {A : Type*} [AddCommGroup A]

/-- Additive group of sequences which factor through some finite cyclic quotient. -/
def periodicSequences (A : Type*) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {f | ∃ n : ℕ, 0 < n ∧ Periodic f n}
  zero_mem' := ⟨1, Nat.one_pos, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨n, hn, hf⟩ ⟨m, hm, hg⟩
    refine ⟨m * n, Nat.mul_pos hm hn, fun i ↦ ?_⟩
    change f (i + m * n) + g (i + m * n) = _
    have hf' : Periodic f (m * n) := hf.nat_mul m
    have hg' : Periodic g (m * n) := by simpa [Nat.mul_comm] using hg.nat_mul n
    rw [hf' i, hg' i]
    rfl
  neg_mem' := by
    rintro f ⟨n, hn, hf⟩
    exact ⟨n, hn, fun i ↦ congrArg Neg.neg (hf i)⟩

/-- The forward difference of a periodic sequence. -/
def periodDifference : periodicSequences A →+ periodicSequences A where
  toFun f := ⟨fun i ↦ f.val (i + 1) - f.val i, by
    obtain ⟨n, hn, hf⟩ := f.property
    refine ⟨n, hn, fun i ↦ ?_⟩
    change f.val (i + n + 1) - f.val (i + n) = _
    rw [show i + n + 1 = i + 1 + n by omega, hf (i + 1), hf i]⟩
  map_zero' := by ext i; simp
  map_add' f g := by
    apply Subtype.ext
    funext i
    change (f.val (i + 1) + g.val (i + 1)) - (f.val i + g.val i) = _
    change _ = (f.val (i + 1) - f.val i) + (g.val (i + 1) - g.val i)
    abel

/-- Repeating the period multiplies its sum by the repetition count. -/
theorem sum_period_multiple {f : ℕ → A} {n : ℕ} (h : Periodic f n) (r : ℕ) :
    ∑ i ∈ range (r * n), f i = r • ∑ i ∈ range n, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, sum_range_add, ih, succ_nsmul]
    congr 1
    apply sum_congr rfl
    intro i _
    simpa [Nat.add_comm] using h.nat_mul r i

/-- A zero period sum provides an explicit primitive by partial summation. -/
theorem mem_periodDifference_of_sum_eq_zero (f : periodicSequences A) {n : ℕ}
    (hn : 0 < n) (hf : Periodic f.val n) (hs : ∑ i ∈ range n, f.val i = 0) :
    f ∈ (periodDifference (A := A)).range := by
  let g (i : ℕ) := ∑ j ∈ range i, f.val j
  have hg : Periodic g n := by
    intro i
    rw [Nat.add_comm i n]
    change ∑ j ∈ range (n + i), f.val j = _
    rw [sum_range_add, hs, zero_add]
    apply sum_congr rfl
    intro j _
    simpa [Nat.add_comm] using hf j
  refine ⟨⟨g, n, hn, hg⟩, Subtype.ext (funext fun i ↦ ?_)⟩
  change (∑ j ∈ range (i + 1), f.val j) - (∑ j ∈ range i, f.val j) = f.val i
  rw [sum_range_succ]
  abel

/-- Over all periods the cokernel has no torsion. A relation for a multiple
of a sequence becomes a zero period sum after refining a common period. -/
theorem periodDifference_saturated (f : periodicSequences A) {d : ℕ} (hd : 0 < d)
    (mem : d • f ∈ (periodDifference (A := A)).range) :
    f ∈ (periodDifference (A := A)).range := by
  obtain ⟨g, hg⟩ := mem
  obtain ⟨n, hn, hfn⟩ := f.property
  obtain ⟨m, hm, hgm⟩ := g.property
  let l := m * n
  have hfl : Periodic f.val l := hfn.nat_mul m
  have hgl : Periodic g.val l := by simpa [l, Nat.mul_comm] using hgm.nat_mul n
  have hdiff (i : ℕ) : g.val (i + 1) - g.val i = d • f.val i :=
    congrArg (fun x : periodicSequences A ↦ x.val i) hg
  have hs : d • ∑ i ∈ range l, f.val i = 0 := by
    rw [Finset.smul_sum]
    simp_rw [← hdiff]
    rw [Finset.sum_range_sub]
    simpa using sub_eq_zero.mpr (by simpa using hgl 0)
  exact mem_periodDifference_of_sum_eq_zero f (Nat.mul_pos hd (Nat.mul_pos hm hn))
    (hfl.nat_mul d) ((sum_period_multiple hfl d).trans hs)

/-- Repeating a period (d) times permits division by (d) modulo differences.
Put the original period sum at one residue class of the longer period. -/
theorem periodDifference_divisible (f : periodicSequences A) {d : ℕ} (hd : 0 < d) :
    ∃ b : periodicSequences A, f - d • b ∈ (periodDifference (A := A)).range := by
  obtain ⟨n, hn, hf⟩ := f.property
  let l := d * n
  have hl : 0 < l := Nat.mul_pos hd hn
  let s := ∑ i ∈ range n, f.val i
  let g (i : ℕ) : A := if i % l = 0 then s else 0
  have hg : Periodic g l := fun i ↦ by simp [g]
  let b : periodicSequences A := ⟨g, l, hl, hg⟩
  have hgsum : ∑ i ∈ range l, b.val i = s := by
    calc
      _ = ∑ i ∈ range l, if i = 0 then s else 0 := by
        apply sum_congr rfl
        intro i hi
        simp only [b, g, Nat.mod_eq_of_lt (mem_range.mp hi)]
      _ = s := by simp [hl]
  have hfl : Periodic f.val l := hf.nat_mul d
  refine ⟨b, mem_periodDifference_of_sum_eq_zero _ hl (fun i ↦ ?_) ?_⟩
  · change f.val (i + l) - d • g (i + l) = f.val i - d • g i
    rw [hfl i, hg i]
  · change ∑ i ∈ range l, (f.val i - d • b.val i) = 0
    rw [sum_sub_distrib, ← Finset.smul_sum, hgsum]
    exact sub_eq_zero.mpr (sum_period_multiple hf d)

/-- In the cokernel of the shift difference, multiplication by every positive
integer is bijective, irrespective of torsion in the original coefficients. -/
theorem periodDifference_cokernel_uniquelyDivisible (d : ℕ) (hd : 0 < d) :
    Function.Bijective (fun q : periodicSequences A ⧸ (periodDifference (A := A)).range ↦ d • q) := by
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero (nsmulAddMonoidHom d : _ →+
        periodicSequences A ⧸ (periodDifference (A := A)).range)).mpr
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H f =>
      intro h
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      apply periodDifference_saturated f hd
      apply (QuotientAddGroup.eq_zero_iff _).mp
      exact h
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H f =>
      obtain ⟨b, hb⟩ := periodDifference_divisible f hd
      refine ⟨QuotientAddGroup.mk b, ?_⟩
      apply Eq.symm
      exact (QuotientAddGroup.eq_iff_sub_mem).mpr hb

end Fpt.BrauerReciprocity
