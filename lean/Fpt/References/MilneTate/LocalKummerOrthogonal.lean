import Fpt.References.MilneTate.CupFourRationalTwo
import Fpt.References.MilneTate.FewRationalTwo
import Fpt.References.MilneTate.LocalNormTransferPerfect
import Fpt.References.MilneTate.KummerDimension
import Fpt.References.MilneTate.CupFieldNatural

/-! Local Kummer self-orthogonality at all places, for arbitrary
Weierstrass coordinates and all reduction types in characteristic three. -/
namespace Fpt.MilneTate
open Fpt.CompletedPlace Fpt.MilneDuality Fpt.Kummer Fpt.EllipticGalois
open Fpt.PoonenStoll.Connecting
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] [Finite k]
private local instance placeChar (p : Place k) : CharP (FieldAt p) 3 :=
  charP_of_injective_ringHom (inclusion p).injective 3

private theorem le_two_or_four (n : ℕ) (h : n ∣ 4) : n ≤ 2 ∨ n = 4 := by
  have hn := Nat.le_of_dvd (by decide : 0 < 4) h
  interval_cases n <;> first | decide | exact False.elim ((by decide : ¬3 ∣ 4) h)

private theorem all_cases {K : Type} [Field K] [CharP K 3] (E : WeierstrassCurve K) [E.IsElliptic]
    (other : Nat.card (torsionTwo (Points E K)) ≤ 2 →
      ∀ x ∈ curveKummer E, ∀ y ∈ curveKummer E, ellipticCup E x y = 0)
    {x y : curveH E} (hx : x ∈ curveKummer E) (hy : y ∈ curveKummer E) : ellipticCup E x y = 0 :=
  (le_two_or_four _ (card_rational_two_dvd_four E)).elim (fun h => other h x hx y hy)
    (fun h => four_rational_kummer_isotropic E h (x:=x) (y:=y) hx hy)

theorem localKummer_cup_zero (p : Place k) (E : WeierstrassCurve (FieldAt p)) [E.IsElliptic]
    {x y : curveH E} (hx : x ∈ curveKummer E) (hy : y ∈ curveKummer E) : ellipticCup E x y = 0 :=
  all_cases (K:=FieldAt p) E (kummer_isotropic_of_at_most_two (k:=k) p E) (x:=x) (y:=y) hx hy

theorem orthogonal_of_perfect_trace (p : Place k)
    (tr : hTwo Gal(SeparableClosure (FieldAt p)/FieldAt p) MuTwo →+ ZMod 2)
    (hp : FieldPerfect (pairingOfInvariant (K:=FieldAt p) tr)) :
    FieldOrthogonal (pairingOfInvariant (K:=FieldAt p) tr) :=
  fieldOrthogonal_of_kummer_isotropic p (pairingOfInvariant (K:=FieldAt p) tr) hp fun E hE x hx y hy => by
    letI := hE
    exact (congrArg tr (localKummer_cup_zero p E (x:=x) (y:=y) hx hy)).trans (map_zero tr)

theorem exists_perfect_selfOrthogonal_at_place (p : Place k) :
    ∃ tr : hTwo Gal(SeparableClosure (FieldAt p)/FieldAt p) MuTwo →+ ZMod 2,
      FieldPerfect (pairingOfInvariant (K:=FieldAt p) tr) ∧ FieldOrthogonal (pairingOfInvariant (K:=FieldAt p) tr) :=
  (exists_perfect_trace_at_place p).elim fun tr hp => ⟨tr,hp,orthogonal_of_perfect_trace p tr hp⟩

end
end Fpt.MilneTate
