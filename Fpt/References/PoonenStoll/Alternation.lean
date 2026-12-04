import Fpt.References.PoonenStoll.Connecting
import Fpt.References.PoonenStoll.OriginDivisor

/-! Poonen–Stoll, Theorem 5, specialized to a genus-one torsor. In the
homogeneous-space construction its Picard connecting class is computed on the torsor
of the *first* argument. The second argument is evaluated using that connecting
class. We prove that the class vanishes on the diagonal, before any choice of
local invariants or any duality theorem is required. -/

namespace Fpt.PoonenStoll
open Fpt.Kummer
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]

/-- The boundary for the degree-zero divisors supported on separable points of
the genus-one torsor represented by z. The kernel consists of divisors with
Abel sum zero. -/
abbrev ellipticBoundary (z : cocycles G A) :=
  Connecting.connecting (Divisor.abelMap z) (Divisor.abelMap_equivariant z)
    (Divisor.abelMap_surjective z)

/-- The diagonal has zero connecting class. The cocycle lift on the torsor
of z is σ ↦ [z(σ)] − [0]. -/
theorem ellipticBoundary_self (z : cocycles G A) :
    ellipticBoundary z (QuotientAddGroup.mk' _ z) = 0 :=
  (Connecting.connecting_eq_zero_iff _ _ _ z).mpr ⟨Divisor.lift z, Divisor.abelMap_lift z⟩

/-- For the convention λ(x) = t_x^*[O] − [O], the Abel sum of λ(x) is −x. -/
theorem ellipticBoundary_neg_self (z : cocycles G A) :
    ellipticBoundary z (-(QuotientAddGroup.mk' _ z)) = 0 := by
  rw [map_neg, ellipticBoundary_self, neg_zero]

variable {T : Type*} [AddCommGroup T] {S : AddSubgroup (continuousHOne G A)}

/-- Vanishing property of the homogeneous-space definition (§3.1). On a
locally trivial torsor x, a zero Picard connecting class permits all the
global and local lifts used to evaluate the pairing to be taken to be zero.
This property refers to arbitrary y, with the divisor action twisted by x. -/
def VanishesOnZeroBoundary (B : S →+ S →+ T) : Prop :=
  ∀ (x y : S) (z : cocycles G A), QuotientAddGroup.mk' _ z = x.val →
    ellipticBoundary z y.val = 0 → B x y = 0

/-- Elliptic Poonen–Stoll alternation for the homogeneous-space pairing.
Finiteness and nondegeneracy play no role in this argument. -/
theorem alternating_of_zeroBoundary (B : S →+ S →+ T) (hB : VanishesOnZeroBoundary B) :
    ∀ x : S, B x x = 0 := by
  intro x
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range x.val
  exact hB x x z hz (hz ▸ ellipticBoundary_self z)

end
end Fpt.PoonenStoll
