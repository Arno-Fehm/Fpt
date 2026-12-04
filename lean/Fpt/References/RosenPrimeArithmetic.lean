import Fpt.References.RosenFunctionFieldFrobenius
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Finiteness.Quotient

/-! Arithmetic properties of the finite primes used in the function-field
Chebotarev theorem. These arguments are independent of the point count. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial
attribute [local instance] FractionRing.liftAlgebra

variable (k L : Type*) [Field k] [Finite k] [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L]
  [IsGalois (RatFunc k) L]

private local instance integralModelConstants : Algebra k (IntegralModel k L) :=
  ((algebraMap (Polynomial k) (IntegralModel k L)).comp C).toAlgebra

private local instance integralModelConstantsTower :
    IsScalarTower k (Polynomial k) (IntegralModel k L) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- At a finite prime of positive degree, the residue field of the
integral model is finite. -/
theorem finite_integral_residue {P : Polynomial k} (hP : P ≠ 0)
    (M : Ideal (IntegralModel k L)) [M.LiesOver (Ideal.span {P})] :
    Finite (IntegralModel k L ⧸ M) := by
  let p := Ideal.span ({P} : Set (Polynomial k))
  let : Module.Finite k (Polynomial k ⧸ p) := (AdjoinRoot.powerBasis hP).finite
  let : Finite (Polynomial k ⧸ p) := Module.finite_of_finite k
  exact Module.finite_of_finite (Polynomial k ⧸ p)

omit [Finite k] [FunctionField k L] [IsGalois (RatFunc k) L] in
theorem constants_tower [Algebra k L] [IsScalarTower k (RatFunc k) L] :
    IsScalarTower k (Polynomial k) L := IsScalarTower.of_algebraMap_eq' (by
  rw [IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) L,
    IsScalarTower.algebraMap_eq k (RatFunc k) L]
  rfl)

/-- Full constants are integral over the base polynomial ring. -/
def constantToIntegral [Algebra k L] [IsScalarTower k (Polynomial k) L] :
    algebraicClosure k L →+* IntegralModel k L where
  toFun a := ⟨a, (mem_algebraicClosure_iff'.1 a.property).tower_top⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The full constant field is finite. Reduction above the prime `T`
embeds it into the finite residue field of the integral closure. -/
theorem finite_full_constants [Algebra k L] [IsScalarTower k (RatFunc k) L] :
    Finite (algebraicClosure k L) := by
  let : IsScalarTower k (Polynomial k) L := constants_tower k L
  let p : Ideal (Polynomial k) := Ideal.span {X}
  let : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  let : FaithfulSMul (Polynomial k) (IntegralModel k L) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (FunctionField.ringOfIntegers.algebraMap_injective k L)
  obtain ⟨M, hM, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := IntegralModel k L) p
  let : M.IsMaximal := hM
  let : M.LiesOver p := hOver
  let : Finite (IntegralModel k L ⧸ M) := finite_integral_residue k L X_ne_zero M
  let j := (Ideal.Quotient.mk M).comp (constantToIntegral k L)
  exact Finite.of_injective j j.injective

/-- An automorphism of the function field agrees on the full constant
field with the arithmetic Frobenius of arbitrarily large degrees.
The degrees can be taken in one progression modulo the constant degree. -/
theorem exists_admissible_degree [Algebra k L] [IsScalarTower k (RatFunc k) L]
    (σ : L ≃ₐ[RatFunc k] L) (lower : ℕ) :
    ∃ n ≥ lower, 0 < n ∧ ∀ z : L, IsAlgebraic k z →
      σ z = z^(Nat.card k^n) := by
  classical
  let := Fintype.ofFinite k
  let C := algebraicClosure k L
  let : Finite C := finite_full_constants k L
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic k C
  let g := (σ.restrictScalars k).algebraicClosure
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k C).surjective g
  change f^i.val = g at hi
  let n := i.val + Module.finrank k C * (lower + 1)
  have bound : lower < n := by
    have pos : 0 < Module.finrank k C := Module.finrank_pos
    dsimp [n]
    nlinarith
  refine ⟨n, bound.le, (Nat.zero_le lower).trans_lt bound, fun z hz => ?_⟩
  have period : f ^ Module.finrank k C = 1 :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k C) ▸ pow_orderOf_eq_one f
  have power : f^n = g := by
    rw [show n = i.val + Module.finrank k C * (lower+1) from rfl, pow_add, pow_mul,
      period, one_pow, mul_one, hi]
  let a : C := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have action := DFunLike.congr_fun power a
  have eval : (f^n) a = a^(Nat.card k^n) := by
    rw [Nat.card_eq_fintype_card, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [eval] at action
  exact (congrArg Subtype.val action).symm

omit [Finite k] [Algebra (Polynomial k) L] [IsScalarTower (Polynomial k) (RatFunc k) L]
  [FunctionField k L] [IsGalois (RatFunc k) L] in
/-- A single admissible twist over a finite extension of degree `r`
can be used over further extensions of degree one modulo the order of
the prescribed automorphism. -/
theorem constant_action_on_progression [Algebra k L]
    (σ : L ≃ₐ[RatFunc k] L) (r m : ℕ)
    (admissible : ∀ z : L, IsAlgebraic k z → σ z = z^(Nat.card k^r))
    (z : L) (hz : IsAlgebraic k z) :
    σ z = z^(Nat.card k^(r*(1+orderOf σ*m))) := by
  have iter (d : ℕ) : (σ^d) z = z^(Nat.card k^(r*d)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, admissible z hz, ← pow_mul, ← pow_add,
        Nat.mul_succ, Nat.add_comm (r*d) r]
  have period : σ^(1+orderOf σ*m) = σ := by
    rw [pow_add, pow_mul, pow_orderOf_eq_one, pow_one, one_pow, mul_one]
  exact (congrArg (fun f : Gal(L/RatFunc k) => f z) period).symm.trans
    (iter (1+orderOf σ*m))

omit [Finite k] in
/-- The ramified finite primes of the integral model lie over divisors
of one nonzero polynomial. -/
theorem exists_ramification_avoidance :
    ∃ d : Polynomial k, d ≠ 0 ∧
      ∀ (P : Polynomial k) (M : Ideal (IntegralModel k L)),
        M.IsMaximal → M.under (Polynomial k) = Ideal.span {P} →
          ¬ P ∣ d → M.ramificationIdx (Polynomial k) = 1 := by
  let A := Polynomial k
  let B := IntegralModel k L
  let e₁ := FractionRing.algEquiv A (RatFunc k)
  let e₂ := FractionRing.algEquiv B L
  let : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective k L)
  let : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    Algebra.IsSeparable.of_equiv_equiv e₁.symm.toRingEquiv e₂.symm.toRingEquiv (by
      ext a
      exact IsFractionRing.algEquiv_commutes e₁.symm e₂.symm a)
  let D := differentIdeal A B
  have hD : D ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have hd : D.under A ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem hx0 hx (IsIntegral.of_finite A x).isAlgebraic
  obtain ⟨d, hdD, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  refine ⟨d, hd0, fun P M hM contract havoid => ?_⟩
  let : M.IsMaximal := hM
  change Ideal.under A M = Ideal.span {P} at contract
  change M.ramificationIdx A = 1
  have hu : Algebra.IsUnramifiedAt A M := not_dvd_differentIdeal_iff.mp (by
    intro dvd
    apply havoid
    rw [← Ideal.mem_span_singleton, ← contract]
    exact Ideal.comap_mono (Ideal.dvd_iff_le.mp dvd) hdD)
  let : Algebra.IsUnramifiedAt A M := hu
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

omit [Finite k] [FunctionField k L] in
/-- Reduction at any finite prime is injective on the full constant
field. A Frobenius relation in the quotient therefore determines the
action of the automorphism on algebraic constants in the function field. -/
theorem constants_of_residue [Algebra k L] [IsScalarTower k (RatFunc k) L]
    (σ : L ≃ₐ[RatFunc k] L) (M : Ideal (IntegralModel k L)) [M.IsMaximal] (n : ℕ)
    (residue : ∀ z : IntegralModel k L,
      Ideal.Quotient.mk M (integralAction k L σ z) = (Ideal.Quotient.mk M z)^n)
    (z : L) (hz : IsAlgebraic k z) : σ z = z^n := by
  let : IsScalarTower k (Polynomial k) L := constants_tower k L
  let C := algebraicClosure k L
  let B := IntegralModel k L
  let j : C →+* B := constantToIntegral k L
  let a : C := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  let b : C := ⟨σ z, mem_algebraicClosure_iff.2 (by
    exact ((hz.isIntegral).map (σ.restrictScalars k).toAlgHom).isAlgebraic)⟩
  have action : integralAction k L σ (j a) = j b := by
    apply Subtype.ext
    exact algebraMap_galRestrict_apply (Polynomial k) σ (j a)
  have equal : b = a^n := by
    apply ((Ideal.Quotient.mk M).comp j).injective
    change Ideal.Quotient.mk M (j b) = Ideal.Quotient.mk M (j (a^n))
    rw [map_pow, map_pow, ← action]
    exact residue (j a)
  exact congrArg Subtype.val equal

end
end Fpt.Rosen
