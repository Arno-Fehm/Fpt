import Fpt.References.MilneConstant.QuotientTateComparison
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Rational Tate coordinates on a product and the ground-field Galois action. -/
namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory AddCommGroup
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

universe u

noncomputable section

set_option quotPrecheck false

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

private def tateProductEquiv (P S : Type u) [AddCommGroup P] [AddCommGroup S] :
    T (P × S) ≃ₗ[R] T P × T S where
  toFun t := (tateModule.map (AddMonoidHom.fst P S) t, tateModule.map (AddMonoidHom.snd P S) t)
  invFun x := ⟨fun n => (x.1.val n, x.2.val n),
    fun n => Prod.ext (tateModule.pow_zsmul_coe x.1 n) (tateModule.pow_zsmul_coe x.2 n),
    fun n => Prod.ext (tateModule.zsmul_coe_succ x.1 n) (tateModule.zsmul_coe_succ x.2 n)⟩
  left_inv t := by
    apply Subtype.ext
    funext n
    exact Prod.eta _
  right_inv x := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' x y := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' a x := Prod.ext (map_smul _ _ _) (map_smul _ _ _)

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
variable {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
  [IsAbelianVariety A] [IsAbelianVariety B]

local instance abelianForTateProduct : IsAbelianVariety (A ⊗ B) := product_abelian A B

local notation "V(" X ")" => (Q ⊗[R] T (Gp (K := K) X))

/-- The rational map on Tate points induced by a ground-field group morphism. -/
def rationalGeometricPointMap (f : A ⟶ B) [IsMonHom f] : V(A) →ₗ[Q] V(B) :=
  (tateModule.map (onGeometricPoints (K := K) f)).baseChange Q

/-- The original action on rational Tate points. -/
def rationalGeometricPointAction (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (σ : K ≃ₐ[k] K) : V(A) →ₗ[Q] V(A) :=
  (tateModule.map (pointAction A σ)).baseChange Q

/-- Rational Tate points of a product are the product of the rational Tate points. -/
def rationalProductTateEquiv : V(A ⊗ B) ≃ₗ[Q] V(A) × V(B) :=
  let e := (tateModule.congr (ℓ := 2) (productGeometricPoints (K := K) (A := A) (B := B)).symm).trans
    (tateProductEquiv (Gp (K := K) A) (Gp (K := K) B))
  (e.baseChange R Q _ _).trans (TensorProduct.prodRight R Q Q _ _)

@[simp]
theorem rationalProductTateEquiv_fst (v : V(A ⊗ B)) :
    ((rationalProductTateEquiv (K := K) (A := A) (B := B)) v).1 =
      rationalGeometricPointMap (fst A B) v := by
  obtain ⟨n,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul v
  simp only [rationalProductTateEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.prodRight_tmul, rationalGeometricPointMap, LinearMap.baseChange_tmul]
  rfl

@[simp]
theorem rationalProductTateEquiv_snd (v : V(A ⊗ B)) :
    ((rationalProductTateEquiv (K := K) (A := A) (B := B)) v).2 =
      rationalGeometricPointMap (snd A B) v := by
  obtain ⟨n,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul v
  simp only [rationalProductTateEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.prodRight_tmul, rationalGeometricPointMap, LinearMap.baseChange_tmul]
  rfl

omit [CharP k 3] in
/-- A ground-field group morphism is equivariant for the original rational Tate action. -/
theorem rationalGeometricPointMap_equivariant (f : A ⟶ B) [IsMonHom f]
    (σ : K ≃ₐ[k] K) (v : V(A)) :
    rationalGeometricPointMap f (rationalGeometricPointAction A σ v) =
      rationalGeometricPointAction B σ (rationalGeometricPointMap f v) := by
  obtain ⟨n,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul v
  simp only [rationalGeometricPointMap, rationalGeometricPointAction, LinearMap.baseChange_tmul]
  congr 1

/-- In product coordinates, the ground-field Galois action acts on each factor. -/
theorem rationalProductTateEquiv_equivariant (σ : K ≃ₐ[k] K) (v : V(A ⊗ B)) :
    rationalProductTateEquiv (K := K) (rationalGeometricPointAction (A ⊗ B) σ v) =
      (rationalGeometricPointAction A σ (rationalProductTateEquiv (K := K) v).1,
       rationalGeometricPointAction B σ (rationalProductTateEquiv (K := K) v).2) := by
  apply Prod.ext
  · simp only [rationalProductTateEquiv_fst, rationalGeometricPointMap_equivariant]
  · simp only [rationalProductTateEquiv_snd, rationalGeometricPointMap_equivariant]

end

end Fpt.MilneConstant.TateGraph
