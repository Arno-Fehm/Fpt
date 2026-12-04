import Fpt.References.MilneLocalEuler.SquareClasses
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Cohomology.SUnitKernel
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Cohomology.SUnitLattice
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.RingTheory.RootsOfUnity.Basic

/-! Scalar square classes from units supported on actual places of a
function field. The place lattice loses one rank to its degree map, whose
image is infinite cyclic for every nonempty support. -/
namespace Fpt.MilneCasselsTate
open AlgebraicCurve FunctionField.SUnits MilneLocalEuler
noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem ord_zero_of_square_ord_zero (p : Place k K) (u : Kˣ)
    (h : p.ord ((u : K)^2) = 0) : p.ord (u : K) = 0 := by
  rw [pow_two, p.ord_mul u.ne_zero u.ne_zero] at h
  omega

/-- Restricting the scalar square-class map to the S-units. -/
def unitSquareClass (S : Finset (Place k K)) : modSquares (units k K S) →* squareClasses K :=
  QuotientGroup.map _ _ (units k K S).subtype (by
    rintro u ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩)

/-- A square root of an S-unit is again an S-unit. -/
theorem unitSquareClass_injective (S : Finset (Place k K)) :
    Function.Injective (unitSquareClass S) := by
  apply (injective_iff_map_eq_one (unitSquareClass S)).mpr
  intro u hu
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ u
  change (QuotientGroup.mk v.val : squareClasses K) = 1 at hu
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff v.val).mp hu
  let xS : units k K S := ⟨x, fun p hp => ord_zero_of_square_ord_zero p x (by
    rw [← Units.val_pow_eq_pow_val, show x ^ 2 = v.val from hx]
    exact v.property p hp)⟩
  exact (QuotientGroup.eq_one_iff v).mpr ⟨xS, Subtype.ext hx⟩

private def unitSquareKernelEquivRoots (S : Finset (Place k K)) :
    (powMonoidHom 2 : units k K S →* units k K S).ker ≃ rootsOfUnity 2 K where
  toFun u := ⟨u.val.val, (mem_rootsOfUnity' 2 u.val.val).mpr (by
    have h := congrArg (fun z : units k K S => (z.val : K)) u.property
    simpa only [powMonoidHom_apply, Subgroup.coe_pow, Subgroup.coe_one,
      Units.val_pow_eq_pow_val, Units.val_one] using h)⟩
  invFun u :=
    let hu := (mem_rootsOfUnity' 2 u.val).mp u.property
    let uS : units k K S := ⟨u.val, fun p _ => ord_zero_of_square_ord_zero p u.val (by
      rw [hu, p.ord_one])⟩
    ⟨uS, by
      change uS ^ 2 = 1
      apply Subtype.ext
      apply Units.ext
      exact hu⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FunctionField k K] [IsCurveOver k K]

private theorem finrank_unitLattice_add_one (S : Finset (Place k K)) (hS : S.Nonempty) :
    Module.finrank ℤ (Additive (units k K S)) + 1 = S.card := by
  classical
  let d := (divisor S).toIntLinearMap
  let deg := (weightedDegree S).toIntLinearMap
  let : Module.Finite ℤ (Additive (units k K S)) := finite_units k K S
  let : Module.Finite ℤ (divisorLattice k K S) := finite_divisorLattice S
  let : Module.IsTorsionFree ℤ (divisorLattice k K S) :=
    (coordinates_injective S).moduleIsTorsionFree _ (coordinates S).toIntLinearMap.map_smul
  let : (divisor S).range.FiniteIndex := finiteIndex_range_divisor k K S
  have hrange : Module.finrank ℤ d.range = Module.finrank ℤ (divisorLattice k K S) :=
    AddSubgroup.finrank_eq_of_finiteIndex (divisor S).range
  have hker : Module.finrank ℤ d.ker = 0 := by
    let : Finite d.ker := finite_ker_divisor k K S
    have h : Module.rank ℤ d.ker = 0 := rank_eq_zero_iff.mpr fun x =>
      ⟨addOrderOf x, Nat.cast_ne_zero.mpr (addOrderOf_pos x).ne',
        by rw [Nat.cast_smul_eq_nsmul]; exact addOrderOf_nsmul_eq_zero x⟩
    exact Module.finrank_eq_of_rank_eq h
  have rankUnits := d.ker.finrank_quotient_add_finrank
  rw [d.quotKerEquivRange.finrank_eq, hrange, hker, add_zero] at rankUnits
  have rankDeg : Module.finrank ℤ deg.range = 1 :=
    (degreeRangeEquivInt S hS).toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)
  have rankLattice : Module.finrank ℤ (divisorLattice k K S) = Module.finrank ℤ deg.ker :=
    (latticeEquivDegreeKernel S).toIntLinearEquiv.finrank_eq
  have rankPi : Module.finrank ℤ (S → ℤ) = S.card :=
    (Module.finrank_fintype_fun_eq_card ℤ).trans (Fintype.card_coe S)
  have h := deg.ker.finrank_quotient_add_finrank
  rw [deg.quotKerEquivRange.finrank_eq, rankDeg, rankPi] at h
  omega

/-- Over a function field with finite constants of odd characteristic,
the S-unit square classes have cardinality `2 ^ S.card` for nonempty S. -/
theorem card_supportedUnitSquareClasses (S : Finset (Place k K)) (hS : S.Nonempty)
    (two : (2 : K) ≠ 0) : Nat.card (modSquares (units k K S)) = 2 ^ S.card := by
  let U := units k K S
  let : Module.Finite ℤ (Additive U) := finite_units k K S
  let : Group.FG U := GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  have hker : Nat.card (powMonoidHom 2 : U →* U).ker = 2 :=
    (Nat.card_congr (unitSquareKernelEquivRoots S)).trans (TauCeti.card_rootsOfUnity_two two)
  change Nat.card (U ⧸ (powMonoidHom 2 : U →* U).range) = _
  rw [← Subgroup.index_eq_card, Subgroup.index_range_powMonoidHom_of_fg U (by decide : (2 : ℕ) ≠ 0),
    hker, ← pow_succ, finrank_unitLattice_add_one S hS]

end
end Fpt.MilneCasselsTate
