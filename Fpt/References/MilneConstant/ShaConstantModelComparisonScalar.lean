import Fpt.References.MilneConstant.ShaArithmeticFrobenius
import Fpt.References.MilneConstant.ShaConstantModelComparisonGalois
import Fpt.References.MilneConstant.LocalMaps

/-! Simultaneous arithmetic Frobenius on the geometric constants and the
elliptic torsion. These actions must come from the same lift to compare
the Kummer coordinates of the descended Picard group. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree Fpt.EllipticGalois FunctionField
noncomputable section
set_option quotPrecheck false
attribute [local instance] Classical.decEq
variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "c₀" => algebraicClosure k D
local instance scalarFullConstants : Algebra (c₀) (κ) := fullConstantsAlgebra k D

/-- Take the square of a Frobenius lift for the full constant field, whose
cardinality is `3^d`. Its action on the original geometric constants is the
`3^(2d)` power map and its action on every elliptic torsion level is `(-3)^d`. -/
theorem exists_geometric_scalar_power :
    ∃ (s : Gal(S/D)) (d : ℕ), 0 < d ∧ Nat.card (c₀) = 3^d ∧
      (∀ n (P : GeometricPoints (constantModel D)), (2 : ℤ)^n • P = 0 →
        s • P = (-3 : ℤ)^d • P) ∧
      ∀ a : κ, geometricConstantRestriction k D s a = a ^ (3 ^ (2*d)) := by
  letI : Finite (c₀) := finite_fullConstants k D
  letI : CharP (c₀) 3 := charP_of_injective_algebraMap (algebraMap k (c₀)).injective 3
  letI : CharP S 3 := charP_of_injective_algebraMap (algebraMap k S).injective 3
  obtain ⟨s,d,hd,card,scalar,power⟩ := exists_arithmetic_scalar_and_power (c₀)
    (E:=D) («S»:=S) (separableConstants_fullConstants k D)
  refine ⟨s,d,hd,card,scalar, fun a => Subtype.ext ?_⟩
  let a' : separableClosure (c₀) S := ⟨(a:S),by
    change (a:S) ∈ separableClosure (c₀) S
    rw [← geometricConstantsOverFull_eq k D]
    exact a.property⟩
  exact (geometricConstantRestriction_coe k D s a).trans (power a')

/-- The cyclotomic exponent is the square of the *same* scalar occurring
on the elliptic two-primary torsion. -/
theorem exists_geometric_scalar_cyclotomic_power :
    ∃ (s : Gal(S/D)) (r : ℤ), r ≠ 1 ∧
      (∀ n (P : GeometricPoints (constantModel D)), (2 : ℤ)^n • P = 0 → s • P = r • P) ∧
      (∀ u : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom u = u ^ (r*r)) ∧
      ∀ a : κ, geometricConstantRestriction k D s a = a ^ (Nat.card (c₀) ^ 2) := by
  obtain ⟨s,d,hd,card,scalar,power⟩ := exists_geometric_scalar_power k D
  refine ⟨s,(-3 : ℤ)^d,?_,scalar,?_,?_⟩
  · intro eq
    have bad : (3 : ℕ)^d = 1 := by simpa [Int.natAbs_pow] using congrArg Int.natAbs eq
    exact (Nat.ne_of_gt (one_lt_pow₀ (by decide : 1 < (3:ℕ)) (Nat.ne_of_gt hd))) bad
  · intro u
    have exp : (-3 : ℤ)^d * (-3)^d = ((3 ^ (2*d) : ℕ) : ℤ) := by
      push_cast
      rw [← mul_pow,pow_mul]
      norm_num
    rw [exp,zpow_natCast]
    exact Units.ext (power u.val)
  · intro a
    rw [card,← pow_mul,Nat.mul_comm d]
    exact power a

/-- The elliptic scalar and the cyclotomic exponent are obtained simultaneously. -/
theorem exists_geometric_scalar_cyclotomic :
    ∃ (s : Gal(S/D)) (r : ℤ), r ≠ 1 ∧
      (∀ n (P : GeometricPoints (constantModel D)), (2 : ℤ)^n • P = 0 → s • P = r • P) ∧
      ∀ u : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom u = u ^ (r*r) := by
  obtain ⟨s,r,hr,scalar,cyclo,_⟩ := exists_geometric_scalar_cyclotomic_power k D
  exact ⟨s,r,hr,scalar,cyclo⟩

end
end Fpt.MilneConstant.ShaTate
