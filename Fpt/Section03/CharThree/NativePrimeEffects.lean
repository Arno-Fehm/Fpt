import Fpt.Section03.CharThree.PrimeRadicals
import Fpt.Section03.CharThree.LocalCubicCoordinates

/-! Observable local consequences of the Frobenius choice for the
pair of quartics, and symmetry in the two sign primes. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace
attribute [local instance] Classical.decEq
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "K" => RatFunc k

abbrev lowerGlobal (a t : K) := HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a)))

def primeClassZero (a t : K) (x : lowerGlobal a t) (ν : FinitePlace k) : Prop :=
  (fieldLocalisation (shortModel (t^2*a) (t^3*a)) (inclusion (some ν : Place k))).hOneTwo x=0

def primeTorsionOrder (a t : K) (ν : FinitePlace k) : ℕ :=
  let v := (some ν : Place k)
  Nat.card (GeometricTwoTorsion (inclusion v a) (inclusion v t) (FieldAt v))

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure NativePrimeEffects (a b t s : K)
    (x y : lowerGlobal a t)
    (P Q f : k[X]) (lower : ℕ) where
  prime : k[X]
  irreducible : Irreducible prime
  monic : prime.Monic
  degree : lower≤prime.natDegree
  avoid : ¬prime∣f*P*Q
  even : Even prime.natDegree
  infinity : IsSquare (polynomialMap (none : Place k) prime)
  old : ∀i : oldBadPrimes f P Q, ∀ (irr : Irreducible i.val),
      IsSquare (polynomialMap (some (primePlace irr) : Place k) prime)
  first_zero : primeClassZero a t x (primePlace irreducible)
  second_nonzero : ¬primeClassZero a t y (primePlace irreducible)
  active : primeTorsionOrder a t (primePlace irreducible)=2
  companion : primeTorsionOrder b s (primePlace irreducible)=1

omit [Finite k] [CharP k 3] in
theorem SeparatedCubicParameters.swap {a b : K} {v w : Valuation K Γ}
    (D : SeparatedCubicParameters a b v w) : SeparatedCubicParameters b a w v :=
  ⟨D.second,D.second_unit,D.first,D.first_unit,D.second_full,D.first_full⟩

/-- The avoidance and old-prime requirements are symmetric in the two distinguished primes. -/
def NativePrimeEffects.swapSigns {a b t s : K}
    {x y : lowerGlobal a t}
    {P Q f : k[X]} {lower : ℕ} (h : NativePrimeEffects a b t s x y Q P f lower) :
    NativePrimeEffects a b t s x y P Q f lower where
  prime := h.prime
  irreducible := h.irreducible
  monic := h.monic
  degree := h.degree
  avoid := by simpa only [mul_assoc,mul_comm P Q] using h.avoid
  even := h.even
  infinity := h.infinity
  old i irr := h.old ⟨i.val,by
    obtain ⟨mem,nP,nQ⟩ := Finset.mem_filter.mp i.property
    exact Finset.mem_filter.mpr ⟨mem,nQ,nP⟩⟩ irr
  first_zero := h.first_zero
  second_nonzero := h.second_nonzero
  active := h.active
  companion := h.companion

end
end Fpt.CharThree
