import Fpt.References.MilneConstant.TateThetaTwoCompatibility
import Fpt.References.MilneConstant.TateThetaFiniteLevel

/-! The integral two-adic pairing constructed from the finite theta commutators. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AddCommGroup
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

variable {k : Type u} [Field k]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
variable (M : A.left.Modules) [M.IsInvertible]

local notation "G" => Additive (𝟙_ (Over (Spec (.of k))) ⟶ A)
local notation "V" => Additive kˣ

private theorem levelKilled (m : ℕ) (x : thetaTorsion A m) : x.val ^ m = 1 :=
  x.property

/-- The theta commutators of a symmetric line bundle form a compatible tower. -/
def thetaTateTower (hsymm : Nonempty (overPullback ι[A] M ≅ M)) :
    TateBilinearTower 2 G V where
  level := thetaFiniteAddPairing A M
  transition n x y := by
    let m := 2^n
    have hm : 2 * m = 2^(n + 1) := (pow_succ' 2 n).symm
    apply Subtype.ext
    change (2 : ℤ) • (thetaFiniteValue A M (n + 1) (2^(n + 1)) rfl x y).val =
      (thetaFiniteValue A M n m rfl
        (torsionLevelTransition 2 x) (torsionLevelTransition 2 y)).val
    rw [thetaFiniteValue_eq A M (n + 1) (2^(n + 1)) (2*m) rfl hm]
    apply Additive.toMul.injective
    change (thetaPairing (thetaTorsion A (2*m)) M (2*m) (levelKilled A (2*m))
        (thetaAtLevel A (n + 1) (2*m) hm x) (thetaAtLevel A (n + 1) (2*m) hm y)) ^ (2 : ℕ) =
      thetaPairing (thetaTorsion A m) M m (levelKilled A m)
        (thetaAtLevel A n m rfl (torsionLevelTransition 2 x))
        (thetaAtLevel A n m rfl (torsionLevelTransition 2 y))
    rw [thetaAtLevel_transition, thetaAtLevel_transition]
    exact (thetaPairing_two_transition A M m hsymm
      (thetaAtLevel A (n + 1) (2*m) hm x) (thetaAtLevel A (n + 1) (2*m) hm y)).symm

variable [Fact (Nat.Prime 2)]

/-- The alternating integral theta pairing with values in the Tate module of the field units. -/
def thetaTatePairing (hsymm : Nonempty (overPullback ι[A] M ≅ M)) :
    tateModule 2 G →ₗ[ℤ_[2]] tateModule 2 G →ₗ[ℤ_[2]] tateModule 2 V :=
  (thetaTateTower A M hsymm).limit

@[simp] theorem thetaTatePairing_level (hsymm : Nonempty (overPullback ι[A] M ≅ M))
    (x y : tateModule 2 G) (n : ℕ) :
    tateLevel 2 (thetaTatePairing A M hsymm x y) n =
      thetaFiniteAddPairing A M n (tateLevel 2 x n) (tateLevel 2 y n) :=
  TateBilinearTower.tateLevel_limit _ _ _ _

@[simp] theorem thetaTatePairing_self (hsymm : Nonempty (overPullback ι[A] M ≅ M))
    (x : tateModule 2 G) : thetaTatePairing A M hsymm x x = 0 := by
  apply Subtype.ext
  funext n
  apply Additive.toMul.injective
  change thetaBilinear (thetaTorsion A (2^n)) M (2^n) (fun w => w.property)
    (thetaAtLevel A n (2^n) rfl (tateLevel 2 x n))
    (thetaAtLevel A n (2^n) rfl (tateLevel 2 x n)) = 1
  exact thetaBilinear_self _ _ _ _ _

end
end Fpt.MilneConstant
