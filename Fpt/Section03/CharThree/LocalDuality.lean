import Fpt.References.MilneArithmeticDuality
import Fpt.References.MilneTate.KummerDimension
import Fpt.Section03.General.LagrangianOrder
import Fpt.Section03.CharThree.LocalTorsionLifting
import Fpt.Section03.CharThree.UnramifiedHalves
import Fpt.Section03.General.CyclicLocalConditions
import Fpt.Section03.General.RationalTorsion
import Fpt.Section03.General.FinitePointFields
import Mathlib.FieldTheory.Finiteness

/-! Consequences of local Tate duality on the actual local Kummer subspace. -/
namespace Fpt.MilneDuality
noncomputable section
open Fpt.CompletedPlace Module
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [Finite k] [CharP k 3]

theorem finrank_localKummer_double (P : Place k) (E : WeierstrassCurve (FieldAt P)) (hE : E.IsElliptic) :
    finrank (ZMod 2) (curveKummer E)+finrank (ZMod 2) (curveKummer E)=finrank (ZMod 2) (curveH E) := by
  let : E.IsElliptic := hE
  exact MilneTate.kummer_half_dimension P E

/-- The order of the actual local Kummer image is the order of the rational
two-torsion. This holds also at primes of bad reduction. -/
theorem card_localKummer (P : Place k) (E : WeierstrassCurve (FieldAt P)) (hE : E.IsElliptic) :
    Nat.card (curveKummer E)=Nat.card (Kummer.torsionTwo (EllipticGalois.Points E (FieldAt P))) := by
  let : E.IsElliptic := hE
  exact MilneTate.elliptic_localKummer_card P E

/-- If Frobenius fixes no nonidentity two-torsion point, the full local
cohomology vanishes. -/
theorem localH_subsingleton (P : Place k) (E : WeierstrassCurve (FieldAt P)) (hE : E.IsElliptic)
    (h : Nat.card (Kummer.torsionTwo (EllipticGalois.Points E (FieldAt P)))=1) : Subsingleton (curveH E) :=
  (Nat.card_eq_one_iff_unique.mp ((localH_card P E hE).2.trans (by rw [h,one_pow]))).1

end
end Fpt.MilneDuality
