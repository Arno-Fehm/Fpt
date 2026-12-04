import Fpt.References.PoonenStoll.OriginLocalisation
import Fpt.References.MilneLocalEuler.TwoTorsion
import Mathlib.GroupTheory.Coset.Basic

/-! Pull back a rational divisor on the twice-twisted torsor by taking all
four halves of every geometric point. Iteration exhibits a rational divisor
of degree `4^n` on an elliptic torsor whose class is killed by `2^n`. -/

namespace Fpt.PoonenStoll.Divisor
open Fpt.Kummer
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
variable (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
  (four : Nat.card (torsionTwo A) = 4) (z : cocycles G A)

private abbrev Fiber (P : A) := {Q : A // 2 • Q = P}

include twice four in
private theorem fiber_card (P : A) : Nat.card (Fiber P) = 4 :=
  (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective twice P)).trans four

private def sumHalves (P : A) : Divisors z := by
  haveI : Finite (Fiber P) := Nat.finite_of_card_ne_zero ((fiber_card twice four P).trans_ne (by decide))
  letI := Fintype.ofFinite (Fiber P)
  exact ∑ Q : Fiber P, point z Q.val

private theorem sumHalves_degree (P : A) : degree z (sumHalves twice four z P) = 4 := by
  haveI : Finite (Fiber P) := Nat.finite_of_card_ne_zero ((fiber_card twice four P).trans_ne (by decide))
  letI := Fintype.ofFinite (Fiber P)
  have hc : Fintype.card (Fiber P) = 4 := (Nat.card_eq_fintype_card).symm.trans (fiber_card twice four P)
  simp [sumHalves,map_sum,hc]

private def pointPerm (σ : G) : A ≃ A where
  toFun Q := z.val σ + σ • Q
  invFun Q := σ⁻¹ • (Q - z.val σ)
  left_inv Q := by simp
  right_inv Q := by simp

private def fiberPerm (σ : G) (P : A) : Fiber P ≃ Fiber ((2 • z).val σ + σ • P) :=
  (pointPerm z σ).subtypeEquiv <| fun Q => by
    change (2 • Q = P) ↔ 2 • (z.val σ + σ • Q) = 2 • z.val σ + σ • P
    rw [nsmul_add, add_right_inj, two_nsmul, two_nsmul, ← smul_add, (MulAction.injective σ).eq_iff]

private theorem sumHalves_smul (σ : G) (P : A) :
    σ • sumHalves twice four z P = sumHalves twice four z ((2 • z).val σ + σ • P) := by
  classical
  let P' := (2 • z).val σ + σ • P
  haveI (Q : A) : Finite (Fiber Q) := Nat.finite_of_card_ne_zero ((fiber_card twice four Q).trans_ne (by decide))
  letI (Q : A) := Fintype.ofFinite (Fiber Q)
  change σ • (∑ Q : Fiber P, point z Q.val) = ∑ Q : Fiber P', point z Q.val
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (fiberPerm z σ P) _ _ fun Q => smul_point z σ Q.val

def divisionPullback : Divisors (2 • z) →+ Divisors z := FreeAbelianGroup.lift (sumHalves twice four z)

private theorem divisionPullback_point (P : A) :
    divisionPullback twice four z (point (2 • z) P) = sumHalves twice four z P :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The point pullback is the sum over any enumeration of its fibre. -/
theorem divisionPullback_point_eq_sum (P : A) (s : Finset A)
    (hs : ∀ Q, Q ∈ s ↔ 2 • Q = P) :
    divisionPullback twice four z (point (2 • z) P) = ∑ Q ∈ s, point z Q := by
  rw [divisionPullback_point]
  have : Finite (Fiber P) := Nat.finite_of_card_ne_zero ((fiber_card twice four P).trans_ne (by decide))
  let _ := Fintype.ofFinite (Fiber P)
  change (∑ Q : Fiber P, point z Q.val) = _
  exact (Finset.sum_subtype s hs (point z)).symm

theorem divisionPullback_degree (D : Divisors (2 • z)) :
    degree z (divisionPullback twice four z D) = 4 * degree (2 • z) D := by
  have hom : (degree z).comp (divisionPullback twice four z) = 4 • degree (2 • z) := by
    apply FreeAbelianGroup.lift_ext
    intro P
    change degree z (divisionPullback twice four z (point (2 • z) P)) = (4 : ℕ) • degree (2 • z) (point (2 • z) P)
    rw [divisionPullback_point,sumHalves_degree,degree_point]
    decide
  simpa [AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] using DFunLike.congr_fun hom D

theorem divisionPullback_smul (σ : G) (D : Divisors (2 • z)) :
    divisionPullback twice four z (σ • D) = σ • divisionPullback twice four z D := by
  have hom : (divisionPullback twice four z).comp (transport (2 • z) σ) =
      (transport z σ).comp (divisionPullback twice four z) := by
    apply FreeAbelianGroup.lift_ext
    intro P
    change divisionPullback twice four z (transport (2 • z) σ (point (2 • z) P)) =
      σ • divisionPullback twice four z (point (2 • z) P)
    rw [transport_point,divisionPullback_point,divisionPullback_point]
    exact (sumHalves_smul twice four z σ P).symm
  exact DFunLike.congr_fun hom D

private def sumTwoTorsion : A := by
  haveI : Finite (torsionTwo A) := Nat.finite_of_card_ne_zero (four.trans_ne (by decide))
  letI := Fintype.ofFinite (torsionTwo A)
  exact ∑ T : torsionTwo A, T.val

private def halvesOf (P R : A) (hR : 2 • R = P) : torsionTwo A ≃ Fiber P where
  toFun T := ⟨R + T.val, by
    rw [nsmul_add, hR, show 2 • T.val = 0 from T.property, add_zero]⟩
  invFun Q := ⟨Q.val - R, by
    change 2 • (Q.val - R) = 0
    rw [nsmul_sub, Q.property, hR, sub_self]⟩
  left_inv T := Subtype.ext (by change R + T.val - R = T.val; abel)
  right_inv Q := Subtype.ext (by change R + (Q.val - R) = Q.val; abel)

private theorem sumHalves_abelSum (P : A) :
    abelSum z (sumHalves twice four z P) = 2 • P + sumTwoTorsion four := by
  classical
  have : Finite (torsionTwo A) := Nat.finite_of_card_ne_zero (four.trans_ne (by decide))
  let := Fintype.ofFinite (torsionTwo A)
  have : Finite (Fiber P) :=
    Nat.finite_of_card_ne_zero ((fiber_card twice four P).trans_ne (by decide))
  let := Fintype.ofFinite (Fiber P)
  obtain ⟨R, hR⟩ := twice P
  have hdouble : 2 • R = P := hR
  have hc : Fintype.card (torsionTwo A) = 4 := Nat.card_eq_fintype_card.symm.trans four
  calc
    _ = ∑ Q : Fiber P, Q.val := by simp [sumHalves, map_sum]
    _ = ∑ T : torsionTwo A, (R + T.val) :=
      (Fintype.sum_equiv (halvesOf P R hdouble) _ _ fun _ => rfl).symm
    _ = 4 • R + sumTwoTorsion four := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hc] <;> rfl
    _ = _ := congrArg (· + sumTwoTorsion four)
      ((mul_nsmul R 2 2).trans (congrArg (fun Q => 2 • Q) hdouble))

/-- Pull back a degree-zero divisor along multiplication by two on the
twisted torsor. -/
def divisionPullbackDegreeZero : degreeZero (2 • z) →+ degreeZero z :=
  ((divisionPullback twice four z).comp (degreeZero (2 • z)).subtype).codRestrict _ (fun D => by
    change degree z (divisionPullback twice four z D.val) = 0
    rw [divisionPullback_degree, show degree (2 • z) D.val = 0 from D.property, mul_zero])

theorem divisionPullbackDegreeZero_equivariant (σ : G) (D : degreeZero (2 • z)) :
    divisionPullbackDegreeZero twice four z (σ • D) =
      σ • divisionPullbackDegreeZero twice four z D :=
  Subtype.ext (divisionPullback_smul twice four z σ D.val)

/-- The Abel sum of the four halves of a point differs from twice the
point by a fixed constant. On degree-zero divisors the constant cancels. -/
theorem abelMap_divisionPullbackDegreeZero (D : degreeZero (2 • z)) :
    abelMap z (divisionPullbackDegreeZero twice four z D) = 2 • abelMap (2 • z) D := by
  let c : ℤ →+ A :=
    { toFun := fun n => n • sumTwoTorsion four
      map_zero' := zero_zsmul _
      map_add' := fun _ _ => add_zsmul _ _ _ }
  have hom : (abelSum z).comp (divisionPullback twice four z) =
      (2 : ℕ) • abelSum (2 • z) + c.comp (degree (2 • z)) := by
    apply FreeAbelianGroup.lift_ext
    intro P
    change abelSum z (divisionPullback twice four z (point (2 • z) P)) =
      2 • abelSum (2 • z) (point (2 • z) P) + degree (2 • z) (point (2 • z) P) • sumTwoTorsion four
    rw [divisionPullback_point, sumHalves_abelSum, abelSum_point, degree_point, one_zsmul]
  have h := DFunLike.congr_fun hom D.val
  change abelSum z (divisionPullback twice four z D.val) =
    2 • abelSum (2 • z) D.val + degree (2 • z) D.val • sumTwoTorsion four at h
  rw [show degree (2 • z) D.val = 0 from D.property, zero_zsmul, add_zero] at h
  exact h

variable [ContinuousSMul G A] [DiscreteTopology A]

include twice four in
theorem exists_fixed_divisor_of_two_power (n : ℕ)
    (killed : (2 ^ n : ℕ) • (QuotientAddGroup.mk' (coboundary G A).range z) = 0) :
    ∃ D : Divisors z, degree z D = (4 ^ n : ℕ) ∧ ∀ σ : G, σ • D = D := by
  induction n generalizing z with
  | zero =>
    have hz : QuotientAddGroup.mk' (coboundary G A).range z = 0 := by simpa using killed
    simpa using (class_zero_iff_fixed_degree_one z).mp hz
  | succ n ih =>
    have hk : (2 ^ n : ℕ) • (QuotientAddGroup.mk' (coboundary G A).range (2 • z)) = 0 := by
      simpa only [map_nsmul, ← mul_nsmul, pow_succ, Nat.mul_comm] using killed
    obtain ⟨D,hd,hσ⟩ := ih (2 • z) hk
    refine ⟨divisionPullback twice four z D, ?_, fun σ => (divisionPullback_smul twice four z σ D).symm.trans (congrArg _ (hσ σ))⟩
    rw [divisionPullback_degree,hd,pow_succ]
    push_cast
    ring

end
end Fpt.PoonenStoll.Divisor
