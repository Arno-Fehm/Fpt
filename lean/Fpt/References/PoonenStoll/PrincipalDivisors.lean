import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.FreeAbelianGroup

/-! The divisor calculation for the elliptic specialization of Poonen–Stoll, §3.1.
We only use divisors supported on rational points after base change. Forgetting the
coefficient of the origin gives a fractional ideal on the affine chart. Its class
is the class of the sum of the points with multiplicity. For degree-zero divisors
this detects principality, including the coefficient at the origin. -/

namespace Fpt.PoonenStoll
namespace PrincipalDivisors

open WeierstrassCurve.Affine
open scoped nonZeroDivisors

noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

/-- On the affine chart the origin contributes the unit ideal. -/
def pointIdeal : W.Point → (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ
  | .zero => 1
  | .some _ _ h => CoordinateRing.XYIdeal' (W := W) h

/-- The product of the point ideals with their integer multiplicities. -/
def divisorIdeal : FreeAbelianGroup W.Point →+
    Additive (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ :=
  FreeAbelianGroup.lift fun P => Additive.ofMul (pointIdeal W P)

/-- Passage to ideal classes carries the fractional ideal of a divisor to its Abel sum. -/
theorem class_divisorIdeal (D : FreeAbelianGroup W.Point) :
    (ClassGroup.mk W.FunctionField).toAdditive (divisorIdeal W D) =
      Point.toClass (FreeAbelianGroup.lift (id : W.Point → W.Point) D) := by
  have h : (ClassGroup.mk W.FunctionField).toAdditive.comp (divisorIdeal W) =
      Point.toClass.comp (FreeAbelianGroup.lift (id : W.Point → W.Point)) := by
    apply FreeAbelianGroup.lift_ext
    rintro (_ | ⟨x, y, h⟩) <;> simp only [AddMonoidHom.comp_apply, divisorIdeal,
      FreeAbelianGroup.lift_apply_of, id_eq]
    · exact (ClassGroup.mk W.FunctionField).map_one
    · rfl
  exact DFunLike.congr_fun h D

/-- The Abel sum is zero exactly when the affine ideal has a single rational-function
generator. The assertion holds over the coefficient field itself. -/
theorem abelSum_eq_zero_iff (D : FreeAbelianGroup W.Point) :
    FreeAbelianGroup.lift (id : W.Point → W.Point) D = 0 ↔
      ∃ f : W.FunctionFieldˣ, toPrincipalIdeal W.CoordinateRing W.FunctionField f =
        (divisorIdeal W D).toMul := by
  rw [← Point.toClass_eq_zero, ← class_divisorIdeal]
  change ClassGroup.mk W.FunctionField (divisorIdeal W D).toMul = 1 ↔ _
  rw [eq_comm, ← map_one (ClassGroup.mk W.FunctionField), ClassGroup.mk_eq_mk]
  simp only [one_mul]

end
end PrincipalDivisors
end Fpt.PoonenStoll
