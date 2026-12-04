import Fpt.References.MilneCasselsTate
import Fpt.References.PoonenStoll.BaseChangeDivisors
import Fpt.References.PoonenStoll.BoundaryLocalisation
import Fpt.References.PoonenStoll.KernelNaturality
import Fpt.References.PoonenStoll.Primary
import Fpt.References.PoonenStoll.PrimaryTorsion
import Fpt.References.PoonenStoll.TorsorBoundary

/-! Poonen and Stoll, *The Cassels–Tate pairing on polarized abelian
varieties*, Ann. of Math. 150 (1999), §3.1, Theorem 5 and Corollary 7.
We use the elliptic-curve specialization. The rational origin divisor induces
the principal polarization, and the group on which the pairing is restricted
is the finite two-primary Tate–Shafarevich group. -/
namespace Fpt.PoonenStoll
noncomputable section
open CharThree
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type} [Field k] [Finite k] [CharP k 3]

open HomogeneousSpace

omit [Finite k] in
/-- The origin divisor gives an explicit evaluation of zero on the diagonal.
For a finite two-primary component, Milne's kernel theorem therefore gives the
alternating nondegenerate pairing required in the characteristic-three descent. -/
theorem casselsTate_twoPrimary_of_duality (a b : RatFunc k) {ha : a ≠ 0}
    [Finite (primarySha a b)] (d : MilneDuality.EllipticCasselsTate a b ha) :
    ∃ B : primarySha a b →+ primarySha a b →+ QModZ,
      (∀ x, B x x = 0) ∧ ∀ x, (∀ y, B x y = 0) → x = 0 := by
  refine ⟨restrictTwoPrimary d.pairing, ?_,
    restrictTwoPrimary_nondegenerate d.pairing (sha_isOfFinAddOrder a b) d.divisible_left⟩
  intro x
  change d.pairing x.val x.val = 0
  exact canonicalRow_self ha d.reciprocity x.val (d.has_lifts x.val)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
/-- The Cassels–Tate pairing on the finite two-primary subgroup of the
Tate–Shafarevich group of an elliptic curve is alternating and nondegenerate
under the skew symmetry and two-primary radical laws for the invariant row. -/
theorem casselsTate_twoPrimary (a b : RatFunc k) (ha : a≠0) [Finite (primarySha a b)]
    (law : MilneDuality.SkewAndPrimaryRadical a b ha) :
    ∃ B : primarySha a b →+ primarySha a b →+ ℚ ⧸ AddSubgroup.zmultiples (1:ℚ),
      (∀ x, B x x=0) ∧ ∀ x, (∀ y, B x y=0) → x=0 := by
  exact casselsTate_twoPrimary_of_duality a b
    (MilneDuality.elliptic_casselsTate_duality a b ha law).some

end
end Fpt.PoonenStoll
