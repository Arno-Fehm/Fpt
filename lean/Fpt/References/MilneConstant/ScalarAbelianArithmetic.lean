import Fpt.References.MilneConstant.ScalarAbelianLift
import Fpt.References.MilneConstant.ShaConstantModelComparisonScalarPoints

/-! The scalar determining the abelian part required for characteristic three is
fixed explicitly by the finite field of constants. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AddCommGroup Fpt.CharThree Fpt.MilneConstant.TateGraph
noncomputable section
set_option quotPrecheck false
variable (c : Type) [Field c] [Finite c] [CharP c 3]

def ellipticFrobeniusScalar : ℤ := (-3:ℤ)^Nat.log 3 (Nat.card c)

variable {K : Type} [Field K] [CharP K 3] [Algebra c K]
local notation "E" => (constantModel K).toAffine.Point
attribute [local instance] Classical.decEq

theorem elliptic_scalar_of_square (σ : K ≃ₐ[c] K) (power : ∀ a : K, σ a=a^(Nat.card c ^ 2)) (x : E) :
    constantCoefficientAction σ.toRingHom x = ellipticFrobeniusScalar c • x := by
  let h := Nat.log 3 (Nat.card c)
  have hc : 3 ^ h = Nat.card c := by
    simpa [h,ringChar.eq c 3] using (AlgebraicGeometry.FiniteField.ringChar_pow_log_card (k:=c))
  apply constantCoefficientAction_of_even_power σ.toRingHom h
  intro a
  exact (power a).trans (congrArg (fun m : ℕ => a^m) (by rw [Nat.mul_comm 2 h, pow_mul,hc]))

theorem elliptic_tate_scalar_of_square (σ : K ≃ₐ[c] K) (power : ∀ a : K, σ a=a^(Nat.card c ^ 2))
    (x : tateModule 2 E) :
    tateModule.map (constantCoefficientAction σ.toRingHom) x = ellipticFrobeniusScalar c • x :=
  Subtype.ext (funext fun n => elliptic_scalar_of_square c σ power (x.1 n))

variable (J : Over (Spec (.of c))) [GrpObj J] [IsAbelianVariety J]

/-- A map commuting with squared Frobenius automatically factors through
the one abelian subvariety cut out by the explicit elliptic scalar. -/
theorem lift_elliptic_tate_map (σ : K ≃ₐ[c] K) (power : ∀ a : K, σ a=a^(Nat.card c ^ 2))
    (L : tateModule 2 E →ₗ[ℤ_[2]] tateModule 2 (Gp (K:=K) J))
    (equivariance : ∀ u n, geometricBaseAut σ ≫ ((L u).1 n).toMul =
      ((L (tateModule.map (constantCoefficientAction σ.toRingHom) u)).1 n).toMul) :
    ∃! U : tateModule 2 E →ₗ[ℤ_[2]] tateModule 2 (Gp (K:=K) (scalarAbelianFactor J 2 (ellipticFrobeniusScalar c))),
      (scalarAbelianTateInclusion J 2 (ellipticFrobeniusScalar c)).comp U = L := by
  apply lift_to_scalar_abelian_factor J 2 (ellipticFrobeniusScalar c) σ power L
  intro u n
  exact (equivariance u n).trans (congrArg (fun t : tateModule 2 (Gp (K:=K) J) => (t.1 n).toMul)
    ((congrArg L (elliptic_tate_scalar_of_square c σ power u)).trans (map_zsmul L _ _)))

end
end Fpt.MilneConstant.ShaTate
