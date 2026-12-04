import Fpt.References.MilneConstant.ActualRationalTateMaps
import Fpt.References.MilneConstant.MixedTateSplitting

/-! Clearing dyadic denominators in the rational span of actual Tate maps. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AddCommGroup
open Fpt.CharThree TateGraph
open scoped TensorProduct

universe u

noncomputable section
set_option quotPrecheck false

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

namespace TateGraph

private theorem padic_clear_power_two (c : Q) :
    ∃ (n : ℕ) (b : R), algebraMap R Q b = (2 : Q)^n * c := by
  obtain ⟨n, b, rfl⟩ := Padic.exists_eq_inv_pow_mul c
  refine ⟨n, b, ?_⟩
  change (b : Q) = (2 : Q)^n * (((2 : Q)^n)⁻¹ * (b : Q))
  rw [← _root_.mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : Q) ≠ 0)),
    _root_.one_mul]

section
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable {E J : Over (Spec (.of k))} [GrpObj E] [GrpObj J]
  [IsAbelianVariety E] [IsAbelianVariety J]

local notation "Tₑ" => T (Gp (k := k) (K := K) E)
local notation "Tⱼ" => T (Gp (k := k) (K := K) J)
local notation "Vₑ" => Q ⊗[R] Tₑ
local notation "Vⱼ" => Q ⊗[R] Tⱼ
local notation "P" => geometricMixedSpan (K := K) (J := E) (E := J)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem baseChange_integral_scalar (b : R) (u : Tₑ →ₗ[R] Tⱼ) :
    (b • u).baseChange Q = (algebraMap R Q b) • u.baseChange Q := by
  rw [LinearMap.baseChange_smul, IsScalarTower.algebraMap_smul Q]

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem baseChange_power_two (n : ℕ) (u : Tₑ →ₗ[R] Tⱼ) :
    (((2 : R)^n) • u).baseChange Q = (2 : Q)^n • u.baseChange Q := by
  rw [baseChange_integral_scalar, map_pow, map_ofNat]

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
/-- Every map in the rational span has an integral lift after multiplying by
a power of two, and the lift belongs to the integral mixed span. -/
theorem clear_rationalTateSpan {g : Vₑ →ₗ[Q] Vⱼ}
    (hg : g ∈ rationalTateSpan (K := K) E J) :
    ∃ (n : ℕ) (v : Tₑ →ₗ[R] Tⱼ), v ∈ P ∧ v.baseChange Q = (2 : Q)^n • g := by
  change g ∈ Submodule.span Q (actualTateMaps (K := K) E J : Set _) at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f, hf, rfl⟩ := hg
    let := hf
    exact ⟨0, morphismTate (K := K) f, Submodule.subset_span ⟨f, hf, rfl⟩,
      by simp [morphismTate, rationalGeometricPointMap]⟩
  | zero =>
    exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
  | add g h _ _ ig ih =>
    obtain ⟨n, v, hv, eg⟩ := ig
    obtain ⟨m, w, hw, eh⟩ := ih
    refine ⟨n + m, (2 : R)^m • v + (2 : R)^n • w,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hw), ?_⟩
    rw [LinearMap.baseChange_add, baseChange_power_two, baseChange_power_two, eg, eh,
      smul_smul, smul_smul, pow_add, smul_add, mul_comm ((2 : Q)^m) ((2 : Q)^n)]
  | smul a g _ ih =>
    obtain ⟨n, v, hv, eg⟩ := ih
    obtain ⟨m, b, hb⟩ := padic_clear_power_two a
    refine ⟨m + n, b • v, Submodule.smul_mem _ _ hv, ?_⟩
    rw [baseChange_integral_scalar, hb, eg, smul_smul, pow_add, smul_smul]
    congr 1
    ring

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem dyadicBaseChange_injective :
    Function.Injective (fun v : Tₑ →ₗ[R] Tⱼ => v.baseChange Q) := by
  intro v w h
  apply LinearMap.ext
  intro t
  apply rationalTateModule.injective_one_tmul 2 (Gp (k := k) (K := K) J)
  simpa only [LinearMap.baseChange_tmul] using
    congrArg (fun g : Vₑ →ₗ[Q] Vⱼ => g ((1 : Q) ⊗ₜ[R] t)) h

/-- An integral map whose rationalization is in the rational span of actual
ground-field maps belongs to the integral mixed span. -/
theorem geometricMixedSpan_of_baseChange_mem_rationalTateSpan
    (u : Tₑ →ₗ[R] Tⱼ)
    (h : u.baseChange Q ∈ rationalTateSpan (K := K) E J) :
    u ∈ geometricMixedSpan (K := K) (J := E) (E := J) := by
  obtain ⟨n, v, hv, heq⟩ := clear_rationalTateSpan h
  have eq : v = (2 : R)^n • u :=
    (dyadicBaseChange_injective (E := E) (J := J) (K := K))
      (heq.trans (baseChange_power_two n u).symm)
  exact saturated_mixed_span_pow n (eq ▸ hv)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
/-- Integral Galois equivariance is preserved on the rational Tate modules. -/
theorem rationalTateMap_equivariant_of_integral
    (u : Tₑ →ₗ[R] Tⱼ)
    (equiv : ∀ σ t, u (tateModule.map (pointAction E σ) t) = tateModule.map (pointAction J σ) (u t))
    (σ : K ≃ₐ[k] K) (z : Vₑ) :
    u.baseChange Q (rationalGeometricPointAction E σ z) =
      rationalGeometricPointAction J σ (u.baseChange Q z) := by
  obtain ⟨n, t, rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul z
  simp only [rationalGeometricPointAction, LinearMap.baseChange_tmul]
  rw [equiv σ t]

end

variable {k K : Type} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable {E J : Over (Spec (.of k))} [GrpObj E] [GrpObj J]
  [IsAbelianVariety E] [IsAbelianVariety J]

local notation "Tₑ" => T (Gp (k := k) (K := K) E)
local notation "Tⱼ" => T (Gp (k := k) (K := K) J)
local notation "P" => geometricMixedSpan (K := K) (J := E) (E := J)

/-- Rational Tate-span membership for equivariant maps supplies the integral
lattice condition in the mixed Jacobian comparison. -/
theorem rationalMixedSpan_of_baseChange_mem_rationalTateSpan
    (mixed : ∀ u : Tₑ →ₗ[R] Tⱼ,
      (∀ σ t, u (tateModule.map (pointAction E σ) t) = tateModule.map (pointAction J σ) (u t)) →
      u.baseChange Q ∈ rationalTateSpan (K := K) E J) :
    RationalMixedSpan (K := K) E J := by
  intro u equivariant
  have hu : u ∈ P := geometricMixedSpan_of_baseChange_mem_rationalTateSpan u (mixed u equivariant)
  exact ⟨(1 : Q) ⊗ₜ[R] (⟨u, hu⟩ : P), rfl⟩

end TateGraph

private local instance mixedRationalConstantElliptic (l : Type) [Field l] [CharP l 3] :
    (constantModel l).IsElliptic := shortModel_elliptic one_ne_zero

attribute [local instance] ShaTate.constantProjectiveIsAbelian

/-- The rational Tate-span premise for the fixed elliptic source in
characteristic three. -/
def ConstantEllipticRationalTateSpan : Prop :=
  ∀ (l K : Type) [Field l] [Fintype l] [CharP l 3] [Field K] [Algebra l K]
    [IsAlgClosed K] [IsSepClosure l K] (J : Over (Spec (.of l))) [GrpObj J] [IsAbelianVariety J],
    let E := Over.mk (constantModel l).projModelOver
    ∀ u : T (Gp (K := K) E) →ₗ[R] T (Gp (K := K) J),
      (∀ σ t, u (tateModule.map (pointAction E σ) t) = tateModule.map (pointAction J σ) (u t)) →
      u.baseChange Q ∈ rationalTateSpan (K := K) E J

set_option maxHeartbeats 1500000 in
/-- The dyadic span yields the exact lattice comparison used by the
characteristic-three Jacobian argument. -/
theorem constantEllipticMixedHom_of_rationalTateSpan
    (h : ConstantEllipticRationalTateSpan) : ConstantEllipticMixedHom := by
  intro l K _ _ _ _ _ _ _ J _ _
  exact rationalMixedSpan_of_baseChange_mem_rationalTateSpan (K := K)
    (E := Over.mk (constantModel l).projModelOver) (J := J) (h l K J)

/-- The rational Tate-span conclusion suffices for the primary splitting
of each smooth short twist over the characteristic-three rational function field. -/
theorem hasPrimaryTateSplitting_of_constantEllipticRationalTateSpan
    (h : ConstantEllipticRationalTateSpan)
    {k : Type} [Field k] [CharP k 3] [Finite k]
    (a b : RatFunc k) (ha : a ≠ 0) : HasPrimaryTateSplitting a b :=
  hasPrimaryTateSplitting_of_mixedHom (constantEllipticMixedHom_of_rationalTateSpan h) a b ha

end
end Fpt.MilneConstant
