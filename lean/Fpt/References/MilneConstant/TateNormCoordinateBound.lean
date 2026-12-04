import Fpt.References.MilneConstant.TatePolynomialCoordinateCount
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! A dimension bound for a finite-dimensional subspace whose norms lie in a fixed subspace. -/

namespace Fpt.MilneConstant

open MvPolynomial

/-- In the affine chart of a normal integral scheme, the field norm of an integral section
lies in the chart ring. -/
theorem exists_algebraMap_eq_norm_of_isIntegral {A K E : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field E]
    [Algebra A K] [IsFractionRing A K] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    {x : E} (hx : IsIntegral A x) : ∃ a : A, algebraMap A K a = Algebra.norm K x := by
  let a := IsIntegralClosure.mk' (R := A) A (Algebra.norm K x) (Algebra.isIntegral_norm K hx)
  exact ⟨a, IsIntegralClosure.algebraMap_mk' _ _ _⟩

/-- Apply a linear functional to coefficients without changing evaluation at rational arguments. -/
private theorem eval_coeff_linear {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (P : MvPolynomial σ K) (l : K →ₗ[k] k) (x : σ → k) :
    eval x (∑ d ∈ P.support, monomial d (l (P.coeff d))) =
      l (eval (fun i => algebraMap k K (x i)) P) := by
  classical
  rw [eval_sum, eval_eq (fun i => algebraMap k K (x i)) P, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [eval_monomial]
  have h : d.prod (fun i e => algebraMap k K (x i) ^ e) =
      algebraMap k K (d.prod fun i e => x i ^ e) := by
    simp [Finsupp.prod, map_prod]
  change _ = l (P.coeff d * d.prod (fun i e => algebraMap k K (x i) ^ e))
  rw [h, mul_comm (P.coeff d)]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- If the norms of a finite-dimensional subspace of a finite field extension lie in a
finite-dimensional subspace of the base field, its dimension cannot exceed that of the
latter. The dimensions are over a common algebraically closed subfield. -/
theorem finrank_le_of_norm_mem_submodule {k K E : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Field E] [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E]
    [FiniteDimensional K E]
    (V : Submodule k E) (W : Submodule k K) [FiniteDimensional k V] [FiniteDimensional k W]
    (h : ∀ v : V, Algebra.norm K (v : E) ∈ W) :
    Module.finrank k V ≤ Module.finrank k W := by
  classical
  let r := Module.finrank k V
  let t := Module.finrank k W
  let bV := Module.finBasis k V
  let bW := Module.finBasis k W
  let bE := Module.finBasis K E
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let l (j : Fin t) : K →ₗ[k] k := bW.coord j ∘ₗ W.projectionOnto W' hW'
  let A (i : Fin r) := Algebra.leftMulMatrix bE (bV i : E)
  let mat : Matrix (Fin (Module.finrank K E)) (Fin (Module.finrank K E))
      (MvPolynomial (Fin r) K) :=
    ∑ i : Fin r, (X i : MvPolynomial (Fin r) K) •
      (A i).map (C : K →+* MvPolynomial (Fin r) K)
  let P := mat.det
  let f (j : Fin t) : MvPolynomial (Fin r) k :=
    ∑ d ∈ P.support, monomial d (l j (P.coeff d))
  have he (x : Fin r → k) :
      eval (fun i => algebraMap k K (x i)) P = Algebra.norm K (bV.equivFun.symm x : E) := by
    let ε := eval (fun i => algebraMap k K (x i))
    change ε mat.det = _
    rw [RingHom.map_det, Algebra.norm_eq_matrix_det bE]
    congr 1
    ext a b
    change ε (mat a b) = Algebra.leftMulMatrix bE (bV.equivFun.symm x : E) a b
    simp only [mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    simp only [bV.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum,
      Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, eval_X, eval_C]
    change algebraMap k K (x i) * A i a b =
      Algebra.leftMulMatrix bE (x i • (bV i : E)) a b
    rw [← IsScalarTower.algebraMap_smul K (x i) (bV i : E), map_smul]
    rfl
  apply le_card_of_polynomials_zeroLocus_origin f
  ext x
  rw [zeroLocus_span]
  change (∀ p ∈ Set.range f, aeval x p = 0) ↔ x = 0
  have hf (j : Fin t) : aeval x (f j) = l j (Algebra.norm K (bV.equivFun.symm x : E)) :=
    (eval_coeff_linear P (l j) x).trans (congrArg (l j) (he x))
  constructor
  · intro hx
    let z : W := ⟨Algebra.norm K (bV.equivFun.symm x : E), h (bV.equivFun.symm x)⟩
    have hz : z = 0 := by
      apply bW.equivFun.injective
      ext j
      have hzero := hx (f j) ⟨j, rfl⟩
      rw [hf] at hzero
      change l j (z : K) = 0 at hzero
      have hj : l j (z : K) = bW.coord j z :=
        congrArg (bW.coord j) (W.projectionOnto_apply_left hW' z)
      rw [hj] at hzero
      simpa [Module.Basis.equivFun_apply, Module.Basis.coord_apply] using hzero
    have hz' : Algebra.norm K (bV.equivFun.symm x : E) = 0 :=
      congrArg Subtype.val hz
    have hv : bV.equivFun.symm x = 0 :=
      Subtype.ext (not_ne_iff.mp fun hv =>
        (Algebra.norm_ne_zero_iff.mpr hv) hz')
    apply bV.equivFun.symm.injective
    rw [hv, map_zero]
  · rintro rfl _ ⟨j, rfl⟩
    rw [hf, map_zero, ZeroMemClass.coe_zero, Algebra.norm_zero, map_zero]

end Fpt.MilneConstant

