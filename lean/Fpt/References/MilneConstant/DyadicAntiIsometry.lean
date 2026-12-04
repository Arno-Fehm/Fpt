import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! A scalar matrix that reverses the sign of a fourfold product pairing over ℚ₂. -/
namespace Fpt.MilneConstant
open Polynomial Matrix
noncomputable section

private theorem dyadic_sqrt_neg_seven : ∃ a : ℤ_[2], a^2 = -7 := by
  let F : Polynomial ℤ := X^2 + X + 1 + 1
  have h : ‖F.aeval (0 : ℤ_[2])‖ < ‖F.derivative.aeval (0 : ℤ_[2])‖^2 := by
    simp only [F, map_add, map_one, map_pow, aeval_X, zero_pow (by decide : 2 ≠ 0),
      zero_add, derivative_add, derivative_X, derivative_one, derivative_pow,
      mul_zero, add_zero, one_pow, pow_one, norm_one]
    norm_num
    change ‖((2 : ℕ) : ℤ_[2])‖ < 1
    rw [PadicInt.norm_p]
    norm_num
  obtain ⟨z, hz, _⟩ := hensels_lemma h
  have hz' : z^2 + z + 1 + 1 = 0 := by simpa only [F, map_add, map_one, map_pow, aeval_X] using hz
  exact ⟨2*z+1, by linear_combination 4 * hz'⟩

private theorem antiIsometry_of_sqrt {R : Type*} [CommRing R] (a : R) (ha : a^2 = -7) :
    ∃ U : Matrix (Fin 4) (Fin 4) R, U.transpose * U = -1 := by
  refine ⟨!![a, -1, -1, -2; 1, a, -2, 1; 1, 2, a, -1; 2, -1, 1, a], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    ring_nf <;> rw [ha] <;> norm_num

/-- The four-square identity gives an integral dyadic matrix with Gram matrix `-1`. -/
theorem exists_dyadic_antiIsometry :
    ∃ U : Matrix (Fin 4) (Fin 4) ℤ_[2], U.transpose * U = -1 := by
  obtain ⟨a, ha⟩ := dyadic_sqrt_neg_seven
  exact antiIsometry_of_sqrt a ha

section Product
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar matrices act on finite powers of an arbitrary module. -/
def productMatrixAction (U : Matrix ι ι R) : (ι → V) →ₗ[R] (ι → V) where
  toFun x i := ∑ j, U i j • x j
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.smul_sum, smul_comm c]

private theorem productMatrixAction_mul (P Q : Matrix ι ι R) (x : ι → V) :
    productMatrixAction P (productMatrixAction Q x) = productMatrixAction (P*Q) x := by
  ext i
  simp only [productMatrixAction, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

theorem productMatrixAction_injective (U : Matrix ι ι R) (hU : U.transpose * U = -1) :
    Function.Injective (productMatrixAction (V := V) U) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have h := congrArg (productMatrixAction (V := V) U.transpose) hx
  rw [productMatrixAction_mul, hU, map_zero] at h
  ext i
  simpa [productMatrixAction, Matrix.one_apply, ite_smul] using congrFun h i

omit [DecidableEq ι] in
/-- Every operator acting diagonally on the factors commutes with the
scalar matrix. In particular this holds simultaneously for every Galois operator. -/
theorem productMatrixAction_natural (U : Matrix ι ι R) (g : V →ₗ[R] V)
    (x : ι → V) (i : ι) :
    g (productMatrixAction U x i) = productMatrixAction U (fun j => g (x j)) i := by
  simp [productMatrixAction, map_sum, map_smul]

theorem productMatrixAction_pairing (U : Matrix ι ι R) (hU : U.transpose * U = -1)
    (B : LinearMap.BilinForm R V) (x y : ι → V) :
    ∑ i, B (productMatrixAction U x i) (productMatrixAction U y i) =
      - ∑ i, B (x i) (y i) := by
  classical
  calc
    _ = ∑ i, ∑ j, ∑ l, U i j * U i l * B (x j) (y l) := by
      simp [productMatrixAction, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, Finset.mul_sum, smul_eq_mul, mul_assoc]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    _ = ∑ j, ∑ l, (U.transpose * U) j l * B (x j) (y l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp [Matrix.mul_apply, Finset.sum_mul]
    _ = _ := by simp [hU, Matrix.one_apply, ite_mul]
end Product

/-- Every fourfold product of a rational dyadic space admits a scalar
anti-isometry for the sum of any given bilinear form. -/
theorem exists_equivariant_product_antiIsometry_with_inverse {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    [Module.Finite ℚ_[2] V] (B : LinearMap.BilinForm ℚ_[2] V) :
    ∃ j : (Fin 4 → V) ≃ₗ[ℚ_[2]] (Fin 4 → V),
      (∀ x y, ∑ i, B (j x i) (j y i) = - ∑ i, B (x i) (y i)) ∧
      (∀ (g : V →ₗ[ℚ_[2]] V) x i, g (j x i) = j (fun l => g (x l)) i) ∧
      ∃ U : Matrix (Fin 4) (Fin 4) ℚ_[2], ∀ x, j.symm x = productMatrixAction U x := by
  obtain ⟨a, ha⟩ := dyadic_sqrt_neg_seven
  have h : (a : ℚ_[2]) ^ 2 = -7 := by
    change (algebraMap ℤ_[2] ℚ_[2]) a ^ 2 = -7
    rw [← map_pow, ha, map_neg, map_ofNat]
  obtain ⟨U, hU⟩ := antiIsometry_of_sqrt _ h
  let f := productMatrixAction (V := V) U
  have hf : Function.Injective f := productMatrixAction_injective U hU
  let j := LinearEquiv.ofBijective f ⟨hf, f.injective_iff_surjective.mp hf⟩
  refine ⟨j, productMatrixAction_pairing U hU B, productMatrixAction_natural U,
    -U.transpose, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := j.surjective x
  rw [j.symm_apply_apply]
  change y = productMatrixAction (-U.transpose) (productMatrixAction U y)
  rw [productMatrixAction_mul, Matrix.neg_mul, hU, neg_neg]
  ext i
  simp [productMatrixAction, Matrix.one_apply, ite_smul]

theorem exists_equivariant_product_antiIsometry {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    [Module.Finite ℚ_[2] V] (B : LinearMap.BilinForm ℚ_[2] V) :
    ∃ j : (Fin 4 → V) ≃ₗ[ℚ_[2]] (Fin 4 → V),
      (∀ x y, ∑ i, B (j x i) (j y i) = - ∑ i, B (x i) (y i)) ∧
      ∀ (g : V →ₗ[ℚ_[2]] V) x i, g (j x i) = j (fun l => g (x l)) i := by
  obtain ⟨j, anti, comm, _⟩ := exists_equivariant_product_antiIsometry_with_inverse B
  exact ⟨j, anti, comm⟩

theorem exists_product_antiIsometry {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    [Module.Finite ℚ_[2] V] (B : LinearMap.BilinForm ℚ_[2] V) :
    ∃ j : (Fin 4 → V) ≃ₗ[ℚ_[2]] (Fin 4 → V),
      ∀ x y, ∑ i, B (j x i) (j y i) = - ∑ i, B (x i) (y i) := by
  obtain ⟨j, h, _⟩ := exists_equivariant_product_antiIsometry B
  exact ⟨j, h⟩

end
end Fpt.MilneConstant
