import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.TorsionFree

/-! The integral lattice and pairing calculation in Tate's Proposition 1. -/
namespace Fpt.MilneConstant.TatePolarizedLattice
open scoped TensorProduct Pointwise nonZeroDivisors
noncomputable section

section FractionField
variable {R Q V : Type*} [CommRing R] [IsDomain R] [Field Q] [Algebra R Q]
  [IsFractionRing R Q] [AddCommGroup V] [Module R V]

/-- The natural map from a lattice to its rationalization. -/
abbrev toRational : V →ₗ[R] Q ⊗[R] V := TensorProduct.mk R Q V 1

/-- The intersection of a rational subspace with the integral lattice. -/
def integralLattice (W : Submodule Q (Q ⊗[R] V)) : Submodule R V :=
  (W.restrictScalars R).comap toRational

/-- The lattice (X_n), with the power of the uniformizer supplied as a scalar. -/
def congruenceLattice (W : Submodule Q (Q ⊗[R] V)) (a : R) : Submodule R V :=
  integralLattice W ⊔ a • (⊤ : Submodule R V)

omit [IsDomain R] [IsFractionRing R Q] in
theorem mem_integralLattice (W : Submodule Q (Q ⊗[R] V)) (v : V) :
    v ∈ integralLattice W ↔ toRational v ∈ W := Iff.rfl

omit [IsDomain R] [IsFractionRing R Q] in
/-- A linear action that preserves the rational subspace also preserves
the congruence lattice. -/
theorem congruenceLattice_stable (W : Submodule Q (Q ⊗[R] V)) (f : V →ₗ[R] V)
    (stable : ∀ x ∈ W, f.baseChange Q x ∈ W) (a : R)
    {x : V} (hx : x ∈ congruenceLattice W a) : f x ∈ congruenceLattice W a := by
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨t, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
  rw [map_add, map_smul]
  refine Submodule.mem_sup.mpr ⟨f v, ?_, a • f t,
    Submodule.smul_mem_pointwise_smul _ _ _ trivial, rfl⟩
  change toRational (f v) ∈ W
  have h := stable (toRational v) hv
  change (f.baseChange Q) ((1 : Q) ⊗ₜ[R] v) ∈ W at h
  rw [LinearMap.baseChange_tmul] at h
  exact h

private theorem invertibleScalar (d : R⁰) : algebraMap R Q (d : R) ≠ 0 := by
  intro h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
    ((IsFractionRing.injective R Q) (h.trans (map_zero _).symm))

omit [IsDomain R] in
private theorem clearDenominator {M : Type*} [AddCommGroup M] [Module R M]
    (z : Q ⊗[R] M) : ∃ (d : R⁰) (v : M), (d : R) • z = toRational v := by
  obtain ⟨⟨v, d⟩, h⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R Q M 1) z
  exact ⟨d, v, h⟩

private theorem injective_toRational {M : Type*} [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] : Function.Injective (toRational (R := R) (Q := Q) (V := M)) :=
  (IsLocalizedModule.injective_iff_isRegular R⁰ (TensorProduct.mk R Q M 1)).mpr fun d =>
    (isRegular_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)).isSMulRegular

/-- The lattice is saturated, since a nonzero scalar is invertible in the
fraction field. -/
theorem mem_integralLattice_of_smul (W : Submodule Q (Q ⊗[R] V)) {a : R} (ha : a ≠ 0)
    {v : V} (hv : a • v ∈ integralLattice W) : v ∈ integralLattice W := by
  change toRational (a • v) ∈ W at hv
  change toRational v ∈ W
  rw [map_smul, ← IsScalarTower.algebraMap_smul Q] at hv
  have h := W.smul_mem (algebraMap R Q a)⁻¹ hv
  rwa [inv_smul_smul₀ (invertibleScalar (Q := Q) ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩)] at h

theorem torsionFree_quotient_integralLattice (W : Submodule Q (Q ⊗[R] V)) :
    Module.IsTorsionFree R (V ⧸ integralLattice W) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a z hz
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  obtain ⟨v, rfl⟩ := (integralLattice W).mkQ_surjective z
  rw [← map_smul] at hz
  exact (Submodule.Quotient.mk_eq_zero (integralLattice W)).mpr
    (mem_integralLattice_of_smul W ha ((Submodule.Quotient.mk_eq_zero (integralLattice W)).mp hz))

private def integralToSubspace (W : Submodule Q (Q ⊗[R] V)) : integralLattice W →ₗ[R] W :=
  (toRational.comp (integralLattice W).subtype).codRestrict (W.restrictScalars R) Subtype.property

private def extendIntegral (W : Submodule Q (Q ⊗[R] V)) :
    Q ⊗[R] integralLattice W →ₗ[Q] W :=
  TensorProduct.AlgebraTensorModule.lift ((LinearMap.id : Q →ₗ[Q] Q).smulRight (integralToSubspace W))

omit [IsDomain R] [IsFractionRing R Q] in
private theorem extendIntegral_tmul (W : Submodule Q (Q ⊗[R] V)) (a : Q)
    (v : integralLattice W) :
    extendIntegral W (a ⊗ₜ[R] v) = a • integralToSubspace W v := rfl

/-- The intersection lattice spans the original rational subspace. -/
def rationalizedIntegralLattice [Module.IsTorsionFree R V] (W : Submodule Q (Q ⊗[R] V)) :
    Q ⊗[R] integralLattice W ≃ₗ[Q] W := by
  refine LinearEquiv.ofBijective (extendIntegral W) ⟨?_, ?_⟩
  · intro x y heq
    let z := x - y
    have hz : extendIntegral W z = 0 := by rw [map_sub, heq, sub_self]
    obtain ⟨d, v, hv⟩ := clearDenominator z
    have eq := congrArg ((extendIntegral W).restrictScalars R) hv
    rw [map_smul, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      hz, smul_zero] at eq
    change 0 = extendIntegral W ((1 : Q) ⊗ₜ[R] v) at eq
    rw [extendIntegral_tmul, one_smul] at eq
    have vzero : v = 0 := by
      apply Subtype.ext
      apply injective_toRational (R := R) (Q := Q)
      change toRational v.val = toRational (0 : V)
      rw [map_zero]
      exact (congrArg Subtype.val eq).symm
    rw [vzero, map_zero] at hv
    have hzQ : (algebraMap R Q (d : R)) • z = 0 :=
      (IsScalarTower.algebraMap_smul Q (d : R) z).trans hv
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzQ).resolve_left (invertibleScalar (Q := Q) d))
  · intro y
    obtain ⟨d, v, hv⟩ := clearDenominator y.val
    have hmem : v ∈ integralLattice W := by
      change toRational v ∈ W
      rw [← hv, ← IsScalarTower.algebraMap_smul Q]
      exact W.smul_mem _ y.property
    refine ⟨(algebraMap R Q (d : R))⁻¹ ⊗ₜ[R] ⟨v, hmem⟩, ?_⟩
    apply Subtype.ext
    rw [extendIntegral_tmul]
    change (algebraMap R Q (d : R))⁻¹ • toRational v = y.val
    have hvQ : (algebraMap R Q (d : R)) • y.val = toRational v :=
      (IsScalarTower.algebraMap_smul Q (d : R) y.val).trans hv
    rw [← hvQ, inv_smul_smul₀ (invertibleScalar (Q := Q) d)]

theorem finrank_integralLattice [IsPrincipalIdealRing R] [Module.Finite R V]
    [Module.IsTorsionFree R V]
    (W : Submodule Q (Q ⊗[R] V)) :
    Module.finrank R (integralLattice W) = Module.finrank Q W := by
  have : Module.Free R (integralLattice W) := Module.free_of_finite_type_torsion_free'
  calc
    _ = Module.finrank Q (Q ⊗[R] integralLattice W) := Module.finrank_baseChange.symm
    _ = _ := (rationalizedIntegralLattice W).finrank_eq

theorem finrank_quotient_integralLattice [IsPrincipalIdealRing R] [Module.Finite R V]
    [Module.IsTorsionFree R V]
    (W : Submodule Q (Q ⊗[R] V)) :
    Module.finrank R (V ⧸ integralLattice W) =
      Module.finrank R V - Module.finrank Q W := by
  have h := (integralLattice W).finrank_quotient_add_finrank
  rw [finrank_integralLattice W] at h
  omega

variable {U : Type*} [AddCommGroup U] [Module R U]

omit [IsDomain R] [IsFractionRing R Q] in
/-- If the integral pairing vanishes on the intersection lattice, its
restriction to (X_n) is divisible by the chosen scalar. -/
theorem pairing_mem_smul_congruenceLattice (W : Submodule Q (Q ⊗[R] V))
    (B : V →ₗ[R] V →ₗ[R] U)
    (isotropic : ∀ x ∈ integralLattice W, ∀ y ∈ integralLattice W, B x y = 0)
    (a : R) {x y : V} (hx : x ∈ congruenceLattice W a) (hy : y ∈ congruenceLattice W a) :
    B x y ∈ a • (⊤ : Submodule R U) := by
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨x₁, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx₁
  obtain ⟨y₁, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy₁
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨B x₀ y₁ + (B x₁ (y₀ + a • y₁)), trivial, ?_⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    isotropic x₀ hx₀ y₀ hy₀, zero_add, smul_add]
  ac_rfl

/-- Rational isotropy implies the integral vanishing used in the
divisibility calculation. -/
theorem pairing_mem_smul_of_rational_isotropy [Module.IsTorsionFree R U]
    (W : Submodule Q (Q ⊗[R] V)) (B : LinearMap.BilinMap R V U)
    (isotropic : ∀ x ∈ W, ∀ y ∈ W, B.baseChange Q x y = 0)
    (a : R) {x y : V} (hx : x ∈ congruenceLattice W a) (hy : y ∈ congruenceLattice W a) :
    B x y ∈ a • (⊤ : Submodule R U) := by
  apply pairing_mem_smul_congruenceLattice W B _ a hx hy
  intro v hv w hw
  apply injective_toRational (R := R) (Q := Q)
  have h := isotropic (toRational v) hv (toRational w) hw
  change B.baseChange Q ((1 : Q) ⊗ₜ[R] v) ((1 : Q) ⊗ₜ[R] w) = 0 at h
  change (1 : Q) ⊗ₜ[R] B v w = toRational (0 : U)
  rw [map_zero]
  simpa only [LinearMap.BilinMap.baseChange_tmul, one_mul] using h

end FractionField

section Alternating
variable {Q V : Type*} [Field Q] [AddCommGroup V] [Module Q V]

private theorem orthogonal_eq_of_maximal_isotropic (B : LinearMap.BilinForm Q V) (alt : B.IsAlt)
    (W : Submodule Q V) (isotropic : ∀ x ∈ W, ∀ y ∈ W, B x y = 0)
    (maximal : ∀ W' : Submodule Q V, W ≤ W' →
      (∀ x ∈ W', ∀ y ∈ W', B x y = 0) → W' ≤ W) :
    B.orthogonal W = W := by
  apply le_antisymm
  · intro v hv
    let L := Submodule.span Q ({v} : Set V)
    have hv₁ : ∀ x ∈ W, B x v = 0 := (B.mem_orthogonal_iff).mp hv
    have hv₂ : ∀ x ∈ W, B v x = 0 := fun x hx => alt.isRefl _ _ (hv₁ x hx)
    have extIso : ∀ x ∈ W ⊔ L, ∀ y ∈ W ⊔ L, B x y = 0 := by
      intro x hx y hy
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
      simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        isotropic x₀ hx₀ y₀ hy₀, hv₁ x₀ hx₀, hv₂ y₀ hy₀, alt v]
    apply maximal (W ⊔ L) le_sup_left extIso
    exact Submodule.mem_sup.mpr ⟨0, W.zero_mem, v,
      Submodule.subset_span (Set.mem_singleton v), zero_add v⟩
  · intro v hv
    exact (B.mem_orthogonal_iff).mpr fun x hx => isotropic x hx v hv

/-- If the degrees of the quotients by all isotropic level subgroups are
bounded by the growth of a fixed ample bundle, the rational form is nondegenerate. -/
theorem nondegenerate_of_isotropic_degree_bound [Module.Finite Q V]
    (B : LinearMap.BilinForm Q V) (alt : B.IsAlt) (g D : ℕ)
    (dimV : Module.finrank Q V = 2 * g)
    (bound : ∀ W : Submodule Q V, (∀ x ∈ W, ∀ y ∈ W, B x y = 0) →
      ∀ n : ℕ, 2 ^ (n * Module.finrank Q W) ≤ 2 ^ (n * g) * D) :
    B.Nondegenerate := by
  let S : Set (Submodule Q V) := {W | ∀ x ∈ W, ∀ y ∈ W, B x y = 0}
  have nonempty : S.Nonempty := ⟨⊥, by intro x hx y hy; simp_all⟩
  obtain ⟨W, hW, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian Q V) S nonempty
  have eqW := orthogonal_eq_of_maximal_isotropic B alt W hW
    (fun W' le iso => (eq_of_le_of_not_lt le (hmax W' iso)).ge)
  have rankW : Module.finrank Q W ≤ g := by
    by_contra! h
    have powle : (2 : ℕ) ^ (D * (g + 1)) ≤ 2 ^ (D * Module.finrank Q W) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D h)
    have le := powle.trans (bound W hW D)
    rw [Nat.mul_add, Nat.mul_one, pow_add] at le
    have := Nat.le_of_mul_le_mul_left le (by positivity)
    exact (Nat.lt_two_pow_self (n := D)).not_ge this
  have sub : B.orthogonal ⊤ ≤ W := eqW ▸ B.orthogonal_le (show W ≤ ⊤ from le_top)
  have dim := B.finrank_add_finrank_orthogonal alt.isRefl W
  rw [eqW, inf_eq_right.mpr sub, dimV] at dim
  have bot : B.orthogonal ⊤ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have right : ∀ x, (∀ y, B y x = 0) → x = 0 := by
    intro x hx
    have mem : x ∈ B.orthogonal ⊤ := B.mem_orthogonal_iff.mpr (fun y _ => hx y)
    simpa [bot] using mem
  exact ⟨fun x hx => right x (fun y => alt.isRefl _ _ (hx y)), right⟩

/-- A maximal isotropic subspace of a nondegenerate alternating form in
dimension (2g) has dimension (g). -/
theorem finrank_of_maximal_isotropic [Module.Finite Q V] (B : LinearMap.BilinForm Q V)
    (alt : B.IsAlt) (perfect : B.Nondegenerate)
    (W : Submodule Q V) (isotropic : ∀ x ∈ W, ∀ y ∈ W, B x y = 0)
    (maximal : ∀ W' : Submodule Q V, W ≤ W' →
      (∀ x ∈ W', ∀ y ∈ W', B x y = 0) → W' ≤ W)
    (g : ℕ) (rankV : Module.finrank Q V = 2*g) : Module.finrank Q W = g := by
  have h := B.finrank_orthogonal perfect W
  rw [orthogonal_eq_of_maximal_isotropic B alt W isotropic maximal, rankV] at h
  omega

end Alternating

section Padic
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℤ_[p]
local notation "Q" => ℚ_[p]

private theorem map_scaled_top {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (surj : Function.Surjective f) (a : R) :
    (a • (⊤ : Submodule R M)).map f = a • (⊤ : Submodule R N) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  · intro hy
    obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨w, rfl⟩ := surj v
    exact ⟨a • w, Submodule.smul_mem_pointwise_smul _ _ _ trivial, map_smul _ _ _⟩

theorem card_quotient_scaled_top (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (n : ℕ) :
    Nat.card (M ⧸ (p : R)^n • (⊤ : Submodule R M)) = p ^ (n * Module.finrank R M) := by
  classical
  let a := (p : R)^n
  let I : Ideal R := Ideal.span {a}
  let b := (Module.finBasis R M).equivFun
  let s : Submodule R (Fin (Module.finrank R M) → R) :=
    Submodule.pi Set.univ (fun _ => (I : Submodule R R))
  have hpi : a • (⊤ : Submodule R (Fin (Module.finrank R M) → R)) = s := by
    ext y
    rw [Submodule.mem_smul_pointwise_iff_exists]
    change (∃ x, x ∈ (⊤ : Submodule R (Fin (Module.finrank R M) → R)) ∧ a • x = y) ↔ _
    change _ ↔ y ∈ Submodule.pi Set.univ (fun _ => (I : Submodule R R))
    rw [Submodule.mem_pi]
    constructor
    · rintro ⟨v, _, rfl⟩ i _
      exact Ideal.mem_span_singleton.mpr ⟨v i, rfl⟩
    · intro hy
      choose v hv using fun i => Ideal.mem_span_singleton.mp (hy i (Set.mem_univ _))
      exact ⟨v, trivial, funext fun i => (hv i).symm⟩
  have eq : (a • (⊤ : Submodule R M)).map b.toLinearMap = s :=
    (map_scaled_top b.toLinearMap b.surjective a).trans hpi
  let e := (Submodule.Quotient.equiv _ _ b eq).trans <|
    Submodule.quotientPi (fun _ : Fin (Module.finrank R M) => (I : Submodule R R))
  let : NeZero (p^n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let eI : (R ⧸ I) ≃ ZMod (p^n) :=
    ((Ideal.quotEquivOfEq (PadicInt.ker_toZModPow n).symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow n)))).toEquiv
  rw [Nat.card_congr (e.toEquiv.trans (Equiv.piCongrRight fun _ => eI))]
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_mul]

/-- The index of the level-(n) congruence lattice is the power of (p)
given by the codimension of the rational subspace. -/
theorem card_quotient_congruenceLattice {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (W : Submodule Q (Q ⊗[R] V)) (n : ℕ) :
    Nat.card (V ⧸ congruenceLattice W ((p : R)^n)) =
      p ^ (n * (Module.finrank R V - Module.finrank Q W)) := by
  let S := integralLattice W
  have : Module.IsTorsionFree R (V ⧸ S) := torsionFree_quotient_integralLattice W
  have : Module.Free R (V ⧸ S) := Module.free_of_finite_type_torsion_free'
  let P := (p : R)^n • (⊤ : Submodule R V)
  let e := Submodule.quotientQuotientEquivQuotientSup S P
  have eq : P.map S.mkQ = (p : R)^n • (⊤ : Submodule R (V ⧸ S)) :=
    map_scaled_top S.mkQ S.mkQ_surjective _
  change Nat.card (V ⧸ S ⊔ P) = _
  rw [← Nat.card_congr e.toEquiv, eq, card_quotient_scaled_top, finrank_quotient_integralLattice W]

/-- For a half-dimensional isotropic subspace, the index is (p^{ng}). -/
theorem card_quotient_lagrangian {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (W : Submodule Q (Q ⊗[R] V))
    (g n : ℕ) (rankV : Module.finrank R V = 2*g) (rankW : Module.finrank Q W = g) :
    Nat.card (V ⧸ congruenceLattice W ((p : R)^n)) = p^(n*g) := by
  rw [card_quotient_congruenceLattice, rankV, rankW, show 2*g - g = g by omega]

/-- The index for Tate's maximal-isotropic construction, with the half
dimension deduced from nondegeneracy and maximality. -/
theorem card_quotient_maximal_isotropic {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (B : LinearMap.BilinForm Q (Q ⊗[R] V))
    (alt : B.IsAlt) (perfect : B.Nondegenerate)
    (W : Submodule Q (Q ⊗[R] V)) (isotropic : ∀ x ∈ W, ∀ y ∈ W, B x y = 0)
    (maximal : ∀ W' : Submodule Q (Q ⊗[R] V), W ≤ W' →
      (∀ x ∈ W', ∀ y ∈ W', B x y = 0) → W' ≤ W)
    (g n : ℕ) (rankV : Module.finrank R V = 2*g) :
    Nat.card (V ⧸ congruenceLattice W ((p : R)^n)) = p^(n*g) := by
  have rankQ : Module.finrank Q (Q ⊗[R] V) = 2*g :=
    Module.finrank_baseChange.trans rankV
  exact card_quotient_lagrangian W g n rankV
    (finrank_of_maximal_isotropic B alt perfect W isotropic maximal g rankQ)

end Padic
end
end Fpt.MilneConstant.TatePolarizedLattice
