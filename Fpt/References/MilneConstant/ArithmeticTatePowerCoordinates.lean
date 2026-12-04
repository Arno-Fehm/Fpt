import Fpt.References.MilneConstant.ThetaArithmeticProduct
import Fpt.References.MilneConstant.TateLagrangianRecovery
import Mathlib.Algebra.BigOperators.Fin

/-! The Tate coordinates on a ground-field eightfold product. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AddCommGroup
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped TensorProduct

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
universe u

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

section Coordinates

variable {V : Type u} [AddCommGroup V] [Module Q V]

def pairPairToFinFour : ((V × V) × (V × V)) ≃ₗ[Q] (Fin 4 → V) where
  toFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  invFun x := ((x 0, x 1), (x 2, x 3))
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

theorem fourfoldForm_pairPair (B : LinearMap.BilinForm Q V) (x y : (V × V) × (V × V)) :
    fourfoldForm B (pairPairToFinFour x) (pairPairToFinFour y) =
      (B x.1.1 y.1.1 + B x.1.2 y.1.2) + (B x.2.1 y.2.1 + B x.2.2 y.2.2) := by
  rw [fourfoldForm_apply, Fin.sum_univ_four]
  abel

end Coordinates

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]

local notation "V(" A ")" => (Q ⊗[R] T (Gp (K := K) A))

/-- The ground-field fourfold product, bracketed as a square of the square. -/
abbrev groundFourth (A : Over (Spec (.of k))) : Over (Spec (.of k)) := (A ⊗ A) ⊗ (A ⊗ A)

/-- The ground-field eightfold product, bracketed as a square of the fourth power. -/
abbrev groundEighth (A : Over (Spec (.of k))) : Over (Spec (.of k)) :=
  groundFourth A ⊗ groundFourth A

local instance squareAbelian (X : Over (Spec (.of k))) [GrpObj X] [IsAbelianVariety X] :
    IsAbelianVariety (X ⊗ X) := product_abelian X X

variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]

/-- Four Tate coordinates obtained by the iterated scheme projections. -/
def rationalFourthTateEquiv : V(groundFourth A) ≃ₗ[Q] (Fin 4 → V(A)) :=
  (rationalProductTateEquiv (K := K) (A := A ⊗ A) (B := A ⊗ A)).trans
    ((LinearEquiv.prodCongr (rationalProductTateEquiv (K := K) (A := A) (B := A))
       (rationalProductTateEquiv (K := K) (A := A) (B := A))).trans pairPairToFinFour)

set_option maxHeartbeats 1500000 in
/-- The actual eightfold Tate space as two ordered groups of four Tate coordinates. -/
def rationalEighthTateEquiv :
    V(((A ⊗ A) ⊗ (A ⊗ A)) ⊗ ((A ⊗ A) ⊗ (A ⊗ A))) ≃ₗ[Q]
      ((Fin 4 → V(A)) × (Fin 4 → V(A))) :=
  let e := rationalProductTateEquiv (K := K) (A := (A ⊗ A) ⊗ (A ⊗ A))
    (B := (A ⊗ A) ⊗ (A ⊗ A))
  let d := rationalFourthTateEquiv (K := K) A
  e.trans (LinearEquiv.prodCongr d d)

theorem rationalFourthTateEquiv_equivariant (σ : K ≃ₐ[k] K) (x : V(groundFourth A)) :
    rationalFourthTateEquiv A (rationalGeometricPointAction (groundFourth A) σ x) =
      fun i => rationalGeometricPointAction A σ (rationalFourthTateEquiv A x i) := by
  simp only [rationalFourthTateEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    rationalProductTateEquiv_equivariant]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1500000 in
/-- Galois acts componentwise in the eight projection coordinates. -/
theorem rationalEighthTateEquiv_equivariant (σ : K ≃ₐ[k] K) (x : V(groundEighth A)) :
    rationalEighthTateEquiv A (rationalGeometricPointAction (groundEighth A) σ x) =
      ((fun i => rationalGeometricPointAction A σ ((rationalEighthTateEquiv A x).1 i)),
       (fun i => rationalGeometricPointAction A σ ((rationalEighthTateEquiv A x).2 i))) := by
  simp only [rationalEighthTateEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    rationalProductTateEquiv_equivariant,
    rationalFourthTateEquiv_equivariant]

end
end Fpt.MilneConstant.TateGraph
