import Fpt.Section03.CharThree.SelmerLine
import Mathlib.FieldTheory.Galois.Profinite

/-! Torsion of the actual continuous cohomology used to define Sha.
A cocycle with discrete coefficients on a compact group has finite image.
The affine action permutes that image, so summing its points exhibits a
nonzero multiple of the cocycle as a coboundary. -/

namespace Fpt.PoonenStoll
open Kummer QuotientAddGroup

variable {G A : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]

/-- Every continuous first cohomology class of a compact group with
discrete coefficients has finite additive order. -/
theorem continuousHOne_isOfFinAddOrder (x : continuousHOne G A) : IsOfFinAddOrder x := by
  classical
  obtain ⟨z, rfl⟩ := mk'_surjective (coboundary G A).range x
  let R := Set.range z.val
  let : Fintype R := (isCompact_range z.property.1).finite_of_discrete.fintype
  have : Nonempty R := ⟨⟨z.val 1, 1, rfl⟩⟩
  let s : A := ∑ t : R, t.val
  have sum_eq (g : G) : Fintype.card R • z.val g + g • s = s := by
    let act (v : R) : R := ⟨z.val g + g • v.val, by
      obtain ⟨h, hh⟩ := v.property
      exact ⟨g*h, by rw [z.property.2, hh]⟩⟩
    have surj : Function.Surjective act := by
      rintro ⟨v, h, rfl⟩
      refine ⟨⟨z.val (g⁻¹*h), g⁻¹*h, rfl⟩, Subtype.ext ?_⟩
      change z.val g + g • z.val (g⁻¹*h) = z.val h
      rw [← z.property.2, mul_inv_cancel_left]
    have eq := Equiv.sum_comp (Equiv.ofBijective act surj.bijective_of_finite)
      (fun t : R => t.val)
    change (∑ t : R, (z.val g + g • t.val)) = s at eq
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Finset.smul_sum, s] using eq
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Fintype.card R, Fintype.card_pos, ?_⟩
  rw [← map_nsmul]
  apply (eq_zero_iff _).mpr
  refine ⟨-s, Subtype.ext (funext fun g => ?_)⟩
  change g • (-s) - (-s) = Fintype.card R • z.val g
  rw [smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact (eq_sub_of_add_eq (sum_eq g)).symm

open CharThree EllipticGalois
attribute [local instance] Classical.decEq

/-- The everywhere locally trivial classes for the characteristic-three
elliptic model form a torsion group. No finiteness of Sha is required. -/
theorem sha_isOfFinAddOrder {k : Type} [Field k] [CharP k 3]
    (a b : RatFunc k) (x : shaGroup a b) : IsOfFinAddOrder x := by
  have ht := continuousHOne_isOfFinAddOrder
    (G := Gal(SeparableClosure (RatFunc k)/RatFunc k))
    (A := Points (shortModel a b) (SeparableClosure (RatFunc k))) x.val
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hnx⟩

end Fpt.PoonenStoll
