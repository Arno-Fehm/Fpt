import Fpt.References.RosenPrimeArithmetic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! An element integral over the affine line and the local ring at
infinity has constant minimal polynomial. -/

namespace Fpt.MilneSelmer
noncomputable section
open Polynomial
attribute [local instance] Classical.decEq

abbrev InfinityRing (k : Type*) [Field k] := (RatFunc.inftyValuation k).valuationSubring

variable {k L : Type*} [Field k] [Field L] [Algebra (RatFunc k) L]
  [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L] [Algebra k L] [IsScalarTower k (RatFunc k) L]

private theorem polynomial_constant_of_integral_infty (p : k[X])
    (h : RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) p) ≤ 1) : p = C (p.eval 0) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation.polynomial _ hp,WithZero.exp_le_one_iff] at h
  exact (eq_C_of_natDegree_le_zero (by exact_mod_cast h)).trans (congrArg C p.coeff_zero_eq_eval_zero)

/-- Integrality over both rings forces integrality over the field of constants. -/
theorem integral_of_affine_and_infinity [Algebra (InfinityRing k) L]
    [IsScalarTower (InfinityRing k) (RatFunc k) L] (x : L)
    (ha : IsIntegral k[X] x) (hb : IsIntegral (InfinityRing k) x) : IsIntegral k x := by
  let p := minpoly k[X] x
  let q := minpoly (InfinityRing k) x
  let c := p.map (evalRingHom (0 : k))
  have hp : minpoly (RatFunc k) x = p.map (algebraMap k[X] (RatFunc k)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) ha
  have hq : minpoly (RatFunc k) x = q.map (algebraMap (InfinityRing k) (RatFunc k)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hb
  have he : c.map (algebraMap k (RatFunc k)) = minpoly (RatFunc k) x := by
    rw [hp]
    ext n
    have hn := congrArg (fun f : (RatFunc k)[X] => f.coeff n) (hp.symm.trans hq)
    simp only [coeff_map] at hn
    have hv : RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) (p.coeff n)) ≤ 1 := by
      rw [hn]; exact (q.coeff n).property
    have hc := polynomial_constant_of_integral_infty _ hv
    simp only [c,coeff_map,coe_evalRingHom]
    exact (congrArg (algebraMap k[X] (RatFunc k)) hc).symm
  refine ⟨c,(minpoly.monic ha).map _,?_⟩
  change aeval x c = 0
  rw [← aeval_map_algebraMap (A := RatFunc k) x c,he,minpoly.aeval]

/-- The reduction argument for full constants applies to finite separable
extensions, without assuming the extension is already Galois. -/
theorem finite_full_constants_separable [Finite k] [FunctionField k L] [Algebra.IsSeparable (RatFunc k) L] :
    Finite (algebraicClosure k L) := by
  let B := FunctionField.ringOfIntegers k L
  let p : Ideal k[X] := Ideal.span {X}
  let : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  let : FaithfulSMul k[X] B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (FunctionField.ringOfIntegers.algebraMap_injective k L)
  let : Module.Finite k (k[X] ⧸ p) := (AdjoinRoot.powerBasis X_ne_zero).finite
  let : Finite (k[X] ⧸ p) := Module.finite_of_finite k
  obtain ⟨M,hM,hp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p
  let : M.IsMaximal := hM
  let : M.LiesOver p := hp
  let : Finite (B ⧸ M) := Module.finite_of_finite (k[X] ⧸ p)
  let : IsScalarTower k k[X] L := Rosen.constants_tower k L
  let j : algebraicClosure k L →+* B :=
    { toFun := fun a => ⟨a,(mem_algebraicClosure_iff'.mp a.property).tower_top⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact Finite.of_injective ((Ideal.Quotient.mk M).comp j) ((Ideal.Quotient.mk M).comp j).injective

end
end Fpt.MilneSelmer
