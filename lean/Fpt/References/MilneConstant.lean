import Fpt.References.MilneConstant.MarkedPrimaryDivision
import Fpt.References.MilneConstant.ConstantEllipticMixedHomProof

/-! J. S. Milne, *The Tate–Šafarevič group of a constant abelian variety*,
Invent. Math. 6 (1968), Theorem 3. For each marked quartic twist over
the prime field, Section 3 needs the two-adic Tate module of only the
restricted primary classes on one splitting field to vanish. -/
namespace Fpt.MilneConstant
noncomputable section
open CharThree
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "F" => RatFunc k

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

/-- The two-primary consequence of Milne's theorem for the marked twists
over the rational function field in characteristic three used by Section 3. -/
theorem constant_tate_of_marked_quartic {a t : RatFunc (ZMod 3)} (line : MarkedSelmerLine a t) :
    HasPrimaryTateSplitting (t^2*a) (t^3*a) :=
  hasPrimaryTateSplitting_of_mixedHom constantEllipticMixedHom (t^2*a) (t^3*a)
    (mul_ne_zero (pow_ne_zero _ line.twist_ne_zero) line.smooth)

end
end Fpt.MilneConstant
