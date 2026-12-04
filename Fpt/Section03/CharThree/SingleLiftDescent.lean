import Fpt.Section03.CharThree.GlobalDescent
import Fpt.References.MilneCasselsTate
import Fpt.References.MilneCasselsTate.SingleDivision

/-! The characteristic-three descent from the finite-level lifting criterion for E[2]. -/
namespace Fpt.CharThree
open Fpt.MilneCasselsTate Fpt.MilneDuality Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3] [Finite k]

/-- Orthogonality under the actual invariant sum to the local conditions at
level two suffices to lift a class by one level. -/
def TwoSelmerLifting (a b : RatFunc k) (ha : a ≠ 0) : Prop :=
  ∀ (r : ℕ) (u : powerSelmer a b (2^r)),
    (∀ v : powerSelmer a b (2^1), invariantRow a b ha (primaryTorsor a b r u).val
      (primaryTorsor a b 1 v).val = 0) →
    ∃ w : powerSelmer a b (2^r * 2^1),
      lowerLevel (geometricCoboundary (shortModel a b)) (2^1) (2^r) w.val = u.val

theorem trivial_primary_of_twoSelmerLifting (a b : RatFunc k) (ha : a ≠ 0)
    [Finite (primarySha a b)] (size : Nat.card (selmerGroup a b ha) = 2)
    (lift : TwoSelmerLifting a b ha) : Subsingleton (primarySha a b) :=
  selmer_line_of_single_lift a b ha size
    (fun x => (invariantRow a b ha x.val).comp (primarySha a b).subtype)
    (fun x => invariantRow_self a b ha x.val) lift

/-- A marked Selmer line gives the required quartic point using only the
level-two lifting criterion, finiteness of primary Sha and absence of rational two-torsion. -/
theorem MarkedSelmerLine.affinePoint_of_twoSelmerLifting {a t : RatFunc k} (line : MarkedSelmerLine a t)
    [Finite (TwistPrimarySha a t)]
    (lift : TwoSelmerLifting (t^2*a) (t^3*a) (mul_ne_zero (pow_ne_zero _ line.twist_ne_zero) line.smooth))
    (noTwo : ∀ x : Geometric a t (RatFunc k), (2:ℕ) • x = 0 → x = 0) :
    ∃ x y : RatFunc k, x ≠ 0 ∧ y ≠ 0 ∧ y^2 = t*(a*x^4+x+1) := by
  have tr : Subsingleton (TwistPrimarySha a t) := trivial_primary_of_twoSelmerLifting _ _ _ line.card lift
  exact line.affinePoint (D := ℤ) 0 (fun _ => rfl) (fun x _ => tr.elim x 0) noTwo

end
end Fpt.CharThree
