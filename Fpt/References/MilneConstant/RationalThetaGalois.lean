import Fpt.References.MilneConstant.ArithmeticTateProduct
import Fpt.References.MilneConstant.ScalarTatePairing
import Fpt.References.MilneConstant.TateThetaGaloisPairing

/-! Galois acts by similitudes of the rational scalar theta form. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AddCommGroup
open MonoidalCategory MonObj Scheme.Modules
open scoped TensorProduct

noncomputable section
set_option quotPrecheck false
universe u

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]

omit [CharP k 3] [CharP K 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem geometricBaseAut_symm_comp (σ : K ≃ₐ[k] K) :
    geometricBaseAut σ.symm ≫ geometricBaseAut σ = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (σ.symm : K →+* K)) ≫
    Spec.map (CommRingCat.ofHom (σ : K →+* K)) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact σ.symm_apply_apply x

variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "V" => (Q ⊗[R] T (Gp (K := K) A))

private def geometricPointGaloisEquiv (σ : K ≃ₐ[k] K) : Gp (K := K) A ≃+ Gp (K := K) A where
  __ := pointAction A σ
  invFun := pointAction A σ.symm
  left_inv x := by
    apply Additive.toMul.injective
    change geometricBaseAut σ.symm ≫ geometricBaseAut σ ≫ x.toMul = x.toMul
    rw [← Category.assoc, geometricBaseAut_symm_comp, Category.id_comp]
  right_inv x := by
    apply Additive.toMul.injective
    change geometricBaseAut σ ≫ geometricBaseAut σ.symm ≫ x.toMul = x.toMul
    have h : geometricBaseAut σ ≫ geometricBaseAut σ.symm = 𝟙 _ := by
      simpa only [AlgEquiv.symm_symm] using geometricBaseAut_symm_comp σ.symm
    rw [← Category.assoc, h, Category.id_comp]

/-- Galois acts on the rational Tate module by a linear equivalence. -/
def rationalGeometricPointGalois (σ : K ≃ₐ[k] K) : V ≃ₗ[Q] V :=
  (tateModule.congr (ℓ := 2) (geometricPointGaloisEquiv A σ)).baseChange R Q _ _

omit [CharP k 3] [CharP K 3] [IsAlgClosed K] [IsSepClosure k K] in
@[simp]
theorem rationalGeometricPointGalois_apply (σ : K ≃ₐ[k] K) (x : V) :
    rationalGeometricPointGalois A σ x = rationalGeometricPointAction A σ x := by
  obtain ⟨n,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul x
  simp only [rationalGeometricPointGalois, rationalGeometricPointAction,
    LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
  rfl

private def cyclotomicMultiplier (σ : K ≃ₐ[k] K) : R :=
  cyclotomicCoordinate K
    (tateModule.map (ℓ := 2) (Units.map σ.toRingHom.toMonoidHom).toAdditive
      ((cyclotomicCoordinate K).symm 1))

omit [CharP k 3] [IsSepClosure k K] in
private theorem cyclotomicCoordinate_galois (σ : K ≃ₐ[k] K)
    (t : T (Additive Kˣ)) :
    cyclotomicCoordinate K (tateModule.map (ℓ := 2) (Units.map σ.toRingHom.toMonoidHom).toAdditive t) =
      cyclotomicMultiplier σ * cyclotomicCoordinate K t := by
  let e := cyclotomicCoordinate K
  let f := tateModule.map (ℓ := 2) (Units.map σ.toRingHom.toMonoidHom).toAdditive
  have ht : t = e t • e.symm 1 := by
    apply e.injective
    simp
  calc
    e (f t) = e (f (e t • e.symm 1)) := congrArg (fun s => e (f s)) ht
    _ = e t * cyclotomicMultiplier σ := by rw [f.map_smul, e.map_smul]; rfl
    _ = _ := mul_comm _ _

omit [CharP k 3] [IsSepClosure k K] in
private theorem scalarTateForm_similitude {G : Type u} [AddCommGroup G]
    (a : T G →ₗ[R] T G) (b : T G →ₗ[R] T G →ₗ[R] T (Additive Kˣ))
    (σ : K ≃ₐ[k] K) (cov : ∀ s t, b (a s) (a t) =
      tateModule.map (ℓ := 2) (Units.map σ.toRingHom.toMonoidHom).toAdditive (b s t))
    (x y : Q ⊗[R] T G) :
    scalarTateForm b (a.baseChange Q x) (a.baseChange Q y) =
      algebraMap R Q (cyclotomicMultiplier σ) * scalarTateForm b x y := by
  obtain ⟨n,s,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul x
  obtain ⟨m,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul y
  simp only [scalarTateForm, LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
    LinearMap.compr₂_apply, LinearEquiv.coe_coe, cov, cyclotomicCoordinate_galois,
    Algebra.smul_def, map_mul]
  exact mul_assoc _ _ _

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Aₖ" => geometricConstantBaseChange (K := K) A

/-- On the original rational Tate space, Galois scales the scalar theta form. -/
theorem geometricThetaScalar_similitude (L : A.left.Modules) [L.IsInvertible]
    (h : Nonempty (overPullback ι[Aₖ] ((Scheme.Modules.pullback (pullback.fst A.hom β)).obj L) ≅
      (Scheme.Modules.pullback (pullback.fst A.hom β)).obj L))
    (σ : K ≃ₐ[k] K) :
    ∃ c : Q, ∀ x y,
      scalarTateForm (geometricThetaPairing A _ h)
        (rationalGeometricPointGalois A σ x) (rationalGeometricPointGalois A σ y) =
      c * scalarTateForm (geometricThetaPairing A _ h) x y := by
  refine ⟨algebraMap R Q (cyclotomicMultiplier σ), fun x y => ?_⟩
  simp only [rationalGeometricPointGalois_apply]
  exact scalarTateForm_similitude (tateModule.map (pointAction A σ)) _ σ
    (geometricThetaPairing_galois A L h σ) x y

end
end Fpt.MilneConstant.TateGraph
