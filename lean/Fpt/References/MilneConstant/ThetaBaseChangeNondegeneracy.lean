import Fpt.References.MilneConstant.ThetaGeometricNondegeneracy
import Fpt.References.MilneConstant.TateThetaLevelImage
import Fpt.References.MilneConstant.TateThetaBaseChangeSymmetry

/-! The geometric theta form on the Tate module of the original abelian variety. -/
namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AddCommGroup
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open TatePolarizedLattice
open scoped TensorProduct

universe u

noncomputable section

set_option quotPrecheck false

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

private theorem tateModule_congr_trans_cancel {G₀ G₁ G₂ : Type u}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₀ ≃+ G₁) (f : G₂ ≃+ G₁) (x : T G₀) :
    tateModule.congr (ℓ := 2) f (tateModule.congr (ℓ := 2) (e.trans f.symm) x) =
      tateModule.congr (ℓ := 2) e x := by
  apply Subtype.ext
  funext n
  exact f.apply_symm_apply (e (x.val n))

section Cyclotomic

variable {K G₀ G₁ G₂ : Type u} [Field K] [CharP K 3] [IsAlgClosed K]
  [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
local notation "U" => tateModule 2 (Additive Kˣ)

private theorem scalarTateForm_congr
    (e : T G₀ ≃ₗ[R] T G₁) (b : T G₀ →ₗ[R] T G₀ →ₗ[R] U)
    (c : T G₁ →ₗ[R] T G₁ →ₗ[R] U) (h : ∀ x y, c (e x) (e y) = b x y) :
    scalarTateForm b = LinearMap.BilinForm.congr (e.baseChange R Q _ _).symm
      (scalarTateForm c) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨m, s, rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul x
  obtain ⟨n, t, rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul y
  simp only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm, LinearEquiv.baseChange_tmul,
    scalarTateForm, LinearMap.BilinForm.baseChange_tmul, LinearMap.compr₂_apply, h]

private theorem scalarTateForm_trans_congr
    (e : G₀ ≃+ G₁) (f : G₂ ≃+ G₁) (b : T G₁ →ₗ[R] T G₁ →ₗ[R] U) :
    scalarTateForm ((b.compl₂ (tateModule.congr (ℓ := 2) e).toLinearMap).comp
        (tateModule.congr (ℓ := 2) e).toLinearMap) =
      LinearMap.BilinForm.congr
        ((tateModule.congr (ℓ := 2) (e.trans f.symm)).baseChange R Q _ _).symm
        (scalarTateForm (b.compl₁₂ (tateModule.congr (ℓ := 2) f).toLinearMap
          (tateModule.congr (ℓ := 2) f).toLinearMap)) := by
  apply scalarTateForm_congr
  intro x y
  exact congrArg₂ (fun s t => b s t)
    (tateModule_congr_trans_cancel e f x) (tateModule_congr_trans_cancel e f y)

private def rationalCyclotomicCoordinate :
    (Q ⊗[R] U) ≃ₗ[Q] Q :=
  ((cyclotomicCoordinate K).baseChange R Q _ _).trans
    (TensorProduct.AlgebraTensorModule.rid R Q Q)

private theorem scalarTateForm_apply_coordinate
    (b : T G₀ →ₗ[R] T G₀ →ₗ[R] U) (x y : Q ⊗[R] T G₀) :
    scalarTateForm b x y =
      rationalCyclotomicCoordinate (K := K) (LinearMap.BilinMap.baseChange Q b x y) := by
  obtain ⟨m, s, rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul x
  obtain ⟨n, t, rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul y
  simp only [scalarTateForm, LinearMap.BilinForm.baseChange_tmul, LinearMap.compr₂_apply,
    LinearMap.BilinMap.baseChange_tmul, rationalCyclotomicCoordinate, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, LinearEquiv.coe_coe]

private theorem nondegenerate_of_scalarTateForm
    (b : T G₀ →ₗ[R] T G₀ →ₗ[R] U) (hn : (scalarTateForm b).Nondegenerate) :
    (LinearMap.BilinMap.baseChange Q b).Nondegenerate :=
  ⟨fun x hx => hn.1 x fun y => by
      rw [scalarTateForm_apply_coordinate, hx y, map_zero],
    fun y hy => hn.2 y fun x => by
      rw [scalarTateForm_apply_coordinate, hy x, map_zero]⟩

end Cyclotomic

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]

local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "G" => Gp (K := K) A

/-- Identify the original Tate points with the Tate points of the geometric base change
viewed over its own ground field. -/
def geometricBaseChangeTateEquiv : T G ≃ₗ[R] T (Gp (K := K) Aₖ) :=
  tateModule.congr (ℓ := 2)
    ((geometricSections (K := K) A).trans (geometricSelfSections Aₖ).symm)

variable (L : (geometricConstantBaseChange (K := K) A).left.Modules)
  [Scheme.Modules.IsInvertible L]
variable (hsymm : Nonempty (overPullback ι[geometricConstantBaseChange (K := K) A] L ≅ L))

section Scalar

variable [CharP K 3]

set_option linter.defProp false in
/-- The rational scalar forms agree under the Tate equivalence. -/
def geometricThetaScalarForm_eq :=
  scalarTateForm_trans_congr (geometricSections (K := K) A) (geometricSelfSections Aₖ)
    (thetaTatePairing Aₖ L hsymm)

omit [CharP k 3] in
/-- The scalar form of the geometric theta pairing is nondegenerate. -/
theorem geometricThetaScalarForm_nondegenerate (amp : AlgebraicGeometry.IsAmple (Aₖ).hom L) :
    (scalarTateForm (geometricThetaPairing A L hsymm)).Nondegenerate := by
  unfold geometricThetaPairing
  rw [geometricThetaScalarForm_eq]
  exact (selfThetaForm_nondegenerate Aₖ L hsymm amp).congr _

end Scalar

/-- The rational theta pairing with values in the cyclotomic line is nondegenerate. -/
theorem geometricThetaPairing_baseChange_nondegenerate
    (amp : AlgebraicGeometry.IsAmple (Aₖ).hom L) :
    (LinearMap.BilinMap.baseChange Q (geometricThetaPairing A L hsymm)).Nondegenerate := by
  let : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  exact nondegenerate_of_scalarTateForm _
    (geometricThetaScalarForm_nondegenerate A L hsymm amp)

omit L hsymm in
/-- For a symmetric ample bundle over the ground field, pull back the bundle
and use the nondegenerate rational theta pairing on the original Tate module. -/
theorem geometricThetaPairing_baseChange_nondegenerate_of_ample
    (M : A.left.Modules) [M.IsInvertible] (hM : Nonempty (overPullback ι[A] M ≅ M))
    (amp : AlgebraicGeometry.IsAmple A.hom M) :
    (LinearMap.BilinMap.baseChange Q
      (geometricThetaPairing A _
        (nonempty_iso_inv_geometricBaseChange (K := K) A M hM))).Nondegenerate :=
  geometricThetaPairing_baseChange_nondegenerate A _ _ (amp.pullback_of_field K)

end

end Fpt.MilneConstant.TateGraph
