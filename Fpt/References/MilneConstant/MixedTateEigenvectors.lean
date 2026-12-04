import Fpt.References.MilneConstant.MixedTateSaturation
import Fpt.References.MilneConstant.FrobeniusTateEquivariance

/-! Rational mixed Tate realization gives finite integral combinations of
actual morphisms after clearing a power of two. A scalar Frobenius on the
source then allows one to realize individual target eigenvectors. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory AlgebraicGeometry MonObj AddCommGroup
open scoped TensorProduct nonZeroDivisors BigOperators
noncomputable section

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

private theorem clear_rational_module {V : Type*} [AddCommGroup V] [Module R V]
    (z : Q ⊗[R] V) : ∃ n : ℕ, ∃ v : V, (1 : Q) ⊗ₜ[R] v = (2:R)^n • z := by
  let j := TensorProduct.mk R Q V 1
  obtain ⟨⟨v, t⟩, ht⟩ := IsLocalizedModule.surj R⁰ j z
  have h : (t:R) • z = j v := ht
  have ne : (t:R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t.property
  let unit := PadicInt.unitCoeff ne
  let n := (t:R).valuation
  have fact : (t:R) = (unit:R) * (2:R)^n := PadicInt.unitCoeff_spec ne
  refine ⟨n, (↑unit⁻¹:R) • v, ?_⟩
  change j ((↑unit⁻¹:R) • v) = _
  rw [map_smul, ← h, fact, ← mul_smul, ← _root_.mul_assoc, Units.inv_mul, _root_.one_mul]

/-- Membership in the rationalization of a lattice span clears to membership
in the integral span after a power of two. -/
theorem clear_rational_span {V : Type*} [AddCommGroup V] [Module R V]
    [Module.IsTorsionFree R V] (P : Submodule R V) (x : V)
    (rational : (1 : Q) ⊗ₜ[R] x ∈ LinearMap.range (P.subtype.baseChange Q)) :
    ∃ n : ℕ, (2:R)^n • x ∈ P := by
  obtain ⟨z, hz⟩ := rational
  obtain ⟨n, v, hv⟩ := clear_rational_module z
  have eq := congrArg ((P.subtype.baseChange Q).restrictScalars R) hv
  rw [map_smul, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
    LinearMap.baseChange_tmul, hz] at eq
  let j := TensorProduct.mk R Q V 1
  have injective : Function.Injective j :=
    (IsLocalizedModule.injective_iff_isRegular R⁰ j).mpr fun t =>
      (isRegular_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp t.property)).isSMulRegular
  have he : j v.val = j ((2:R)^n • x) := eq.trans (j.map_smul _ _).symm
  exact ⟨n, injective he ▸ v.property⟩

section RationalHom
variable {V Y : Type*} [AddCommGroup V] [Module R V] [AddCommGroup Y] [Module R Y]

private def rationalizeHom :
    Q ⊗[R] (V →ₗ[R] Y) →ₗ[Q] (Q ⊗[R] V) →ₗ[Q] (Q ⊗[R] Y) :=
  TensorProduct.AlgebraTensorModule.lift ((LinearMap.id : Q →ₗ[Q] Q).smulRight
    (LinearMap.baseChangeHom R Q V Y))

private theorem rationalizeHom_tmul (q : Q) (f : V →ₗ[R] Y) :
    rationalizeHom (q ⊗ₜ[R] f) = q • f.baseChange Q := rfl

private theorem rationalizeHom_injective [Module.IsTorsionFree R Y] :
    Function.Injective (rationalizeHom (V := V) (Y := Y)) := by
  intro a b eq
  have zero : rationalizeHom (a - b) = 0 := by rw [map_sub, eq, sub_self]
  obtain ⟨n, f, hf⟩ := clear_rational_module (a - b)
  have image := congrArg (rationalizeHom (V := V) (Y := Y)) hf
  rw [rationalizeHom_tmul, one_smul, ← IsScalarTower.algebraMap_smul Q, map_smul,
    zero, smul_zero] at image
  have fzero : f = 0 := by
    ext t
    let j := TensorProduct.mk R Q Y 1
    have inj : Function.Injective j :=
      (IsLocalizedModule.injective_iff_isRegular R⁰ j).mpr fun s =>
        (isRegular_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.property)).isSMulRegular
    apply inj
    change (1:Q) ⊗ₜ[R] f t = j ((0 : V →ₗ[R] Y) t)
    rw [LinearMap.zero_apply, map_zero]
    simpa only [LinearMap.baseChange_tmul, LinearMap.zero_apply] using
      congrArg (fun L : (Q ⊗[R] V) →ₗ[Q] (Q ⊗[R] Y) => L ((1:Q) ⊗ₜ[R] t)) image
  rw [fzero, TensorProduct.tmul_zero, ← IsScalarTower.algebraMap_smul Q] at hf
  apply sub_eq_zero.mp
  refine (smul_eq_zero.mp hf.symm).resolve_left fun h => ?_
  exact (pow_ne_zero _ (by norm_num : (2:R) ≠ 0))
    ((IsFractionRing.injective R Q) (h.trans (map_zero (algebraMap R Q)).symm))

end RationalHom

variable {l K : Type} [Field l] [Fintype l] [CharP l 3]
    [Field K] [Algebra l K] [IsAlgClosed K] [IsSepClosure l K]
    {E J : Over (Spec (.of l))} [GrpObj E] [IsAbelianVariety E] [GrpObj J] [IsAbelianVariety J]

local notation "V" => T (Gp (K := K) E)
local notation "Y" => T (Gp (K := K) J)
local notation "σ" => FiniteField.frobeniusAlgEquivOfAlgebraic l K

variable (E J) in
/-- The precise rational mixed Hom surjectivity needed below, expressed on
the integral lattice inside its rationalization. -/
def RationalMixedSpan : Prop :=
  ∀ u : V →ₗ[R] Y,
    (∀ g : K ≃ₐ[l] K, ∀ t,
      u (tateModule.map (pointAction E g) t) = tateModule.map (pointAction J g) (u t)) →
    (1 : Q) ⊗ₜ[R] u ∈ LinearMap.range ((geometricMixedSpan (K := K) (J := E) (E := J)).subtype.baseChange Q)

set_option maxHeartbeats 1000000 in
omit [Fintype l] [CharP l 3] [IsAlgClosed K] [IsSepClosure l K] in
/-- The usual rational mixed Hom surjectivity, stated as a finite sum of
Tate maps on the rational Tate modules, implies the lattice-span formulation. -/
theorem rationalMixedSpan_of_rational_tate_maps
    (mixed : ∀ u : V →ₗ[R] Y,
      (∀ g : K ≃ₐ[l] K, ∀ t,
        u (tateModule.map (pointAction E g) t) = tateModule.map (pointAction J g) (u t)) →
      ∃ (m : ℕ) (f : Fin m → (E ⟶ J)) (hf : ∀ i, IsMonHom (f i)) (c : Fin m → Q),
        u.baseChange Q = ∑ i, c i • (letI := hf i; (morphismTate (K := K) (f i)).baseChange Q)) :
    RationalMixedSpan (K := K) E J := by
  intro u equivariant
  obtain ⟨m, f, hf, c, comp⟩ := mixed u equivariant
  let P := geometricMixedSpan (K := K) (J := E) (E := J)
  let v (i : Fin m) : P :=
    letI := hf i
    ⟨morphismTate (K := K) (f i), Submodule.subset_span ⟨f i, hf i, rfl⟩⟩
  refine ⟨∑ i, c i ⊗ₜ[R] v i, rationalizeHom_injective ?_⟩
  rw [map_sum, map_sum, rationalizeHom_tmul, one_smul, comp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LinearMap.baseChange_tmul, rationalizeHom_tmul]
    rfl

set_option maxHeartbeats 1500000 in
/-- At a primitive Tate vector, a rational mixed Hom comparison realizes any
target eigenvector by a finite integral two-adic sum of ground-field maps,
up to a nonzero natural denominator. -/
theorem finite_realization_of_rational_mixed_span
    (mixed : RationalMixedSpan (K := K) E J)
    (ξ : V) (coord : V →ₗ[R] R) (unit : coord ξ = 1)
    (r : ℤ) (sourceScalar : ∀ x : V, tateModule.map (pointAction E (σ)) x = r • x)
    (y : Y) (targetEigen : tateModule.map (pointAction J (σ)) y = r • y) :
    ∃ (d m : ℕ) (f : Fin m → (E ⟶ J)) (hf : ∀ i, IsMonHom (f i)) (c : Fin m → R),
      d ≠ 0 ∧ (∑ i, c i • (letI := hf i; morphismTate (K := K) (f i) ξ)) = (d:R) • y := by
  let u := coord.smulRight y
  have commute (x : V) : u (tateModule.map (pointAction E (σ)) x) =
      tateModule.map (pointAction J (σ)) (u x) := by
    rw [sourceScalar, map_zsmul]
    change r • (coord x • y) = tateModule.map (pointAction J (σ)) (coord x • y)
    rw [map_smul, targetEigen, smul_comm]
  obtain ⟨n, h⟩ := clear_rational_span _ u
    (mixed u (tate_equivariant_of_frobenius E J u commute))
  let H := {f : E ⟶ J // IsMonHom f}
  let act (f : H) : V →ₗ[R] Y := letI := f.property; morphismTate (K := K) f.val
  have spanEq : geometricMixedSpan (K := K) (J := E) (E := J) = Submodule.span R (Set.range act) := by
    change Submodule.span R {w | ∃ (f : E ⟶ J) (_hf : IsMonHom f),
      w = tateModule.map (onGeometricPoints f)} = _
    apply congrArg (Submodule.span R)
    ext z
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨f.val, f.property, rfl⟩
  rw [spanEq] at h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let I := {i // i ∈ c.support}
  let idx := Fintype.equivFin I
  refine ⟨2^n, _, fun i => (idx.symm i).val.val, fun i => (idx.symm i).val.property,
    fun i => c (idx.symm i).val, pow_ne_zero _ (by decide), ?_⟩
  let value (f : H) := c f • act f ξ
  have eval := congrArg (fun L : V →ₗ[R] Y => L ξ) hc
  change (∑ i ∈ c.support, c i • act i) ξ = ((2:R)^n • u) ξ at eval
  simp only [LinearMap.sum_apply, LinearMap.smul_apply] at eval
  have uy : u ξ = y := by change coord ξ • y = y; rw [unit, one_smul]
  rw [uy] at eval
  exact (idx.symm.sum_comp (fun i : I => value i.val)).trans <|
    (Finset.sum_attach c.support value).trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using eval)

end
end Fpt.MilneConstant.TateGraph
