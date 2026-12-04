import Fpt.References.PoonenStoll.HalfTorsorPullback

/-! A multiple of the diagonal divisor cocycle computes the marked
two-torsion argument on the torsor of twice an ambient half. -/

namespace Fpt.PoonenStoll.Divisor
open Fpt.Kummer
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]

/-- Choose a representative of the ambient class whose specified
multiple is the marked Kummer cocycle. -/
theorem exists_cocycle_of_multiple (n : ℕ)
    (onto : Function.Surjective (nsmulAddMonoidHom (α := A) n))
    (y : continuousHOne G A) (w : cocycles G A)
    (hw : QuotientAddGroup.mk' (coboundary G A).range w = n • y) :
    ∃ z : cocycles G A, QuotientAddGroup.mk' (coboundary G A).range z = y ∧ n • z = w := by
  let q := QuotientAddGroup.mk' (coboundary G A).range
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range y
  have zero : q (w - n • u) = 0 := by
    rw [map_sub, map_nsmul, hw, sub_self]
  obtain ⟨P, hP⟩ := (QuotientAddGroup.eq_zero_iff _).mp zero
  obtain ⟨Q, hQ⟩ := onto P
  have hQ' : n • Q = P := hQ
  have qzero : q (coboundary G A Q) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q, rfl⟩
  refine ⟨u + coboundary G A Q, ?_, ?_⟩
  · rw [map_add, qzero, add_zero]
  · rw [nsmul_add, ← map_nsmul, hQ', hP]
    abel

variable [DiscreteTopology A]
  (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
  (four : Nat.card (torsionTwo A) = 4) (z : cocycles G A)

/-- Pull back a multiple of the diagonal divisor cocycle on the doubled torsor. -/
def divisionPullbackDiagonal (m : ℕ) : cocycles G (degreeZero z) := by
  let d := m • lift (2 • z)
  let p := divisionPullbackDegreeZero twice four z
  refine ⟨fun g => p (d.val g), ⟨?_, ?_⟩⟩
  · exact continuous_of_discreteTopology.comp d.property.1
  · intro g h
    change p (d.val (g * h)) = p (d.val g) + g • p (d.val h)
    rw [d.property.2, map_add, divisionPullbackDegreeZero_equivariant twice four z]

theorem divisionPullbackDiagonal_apply (m : ℕ) (g : G) :
    ((divisionPullbackDiagonal twice four z m).val g).val =
      divisionPullback twice four z
        (m • (point (2 • z) ((2 • z).val g) - point (2 • z) 0)) := by
  change ((divisionPullbackDegreeZero twice four z)
    (m • (lift (2 • z)).val g)).val = _
  change divisionPullback twice four z (m • ((lift (2 • z)).val g).val) = _
  rw [lift_apply]

/-- When the specified multiple is killed by two, the pulled divisor
cocycle takes values in the principal divisors. -/
theorem abelMap_divisionPullbackDiagonal (m : ℕ) (g : G)
    (killed : 2 • (m • (2 • z)).val g = 0) :
    abelMap z ((divisionPullbackDiagonal twice four z m).val g) = 0 := by
  change abelMap z (divisionPullbackDegreeZero twice four z (m • (lift (2 • z)).val g)) = _
  rw [abelMap_divisionPullbackDegreeZero, map_nsmul, abelMap_lift]
  exact killed

end
end Fpt.PoonenStoll.Divisor
