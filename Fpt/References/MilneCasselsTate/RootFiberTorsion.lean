import Fpt.References.MilneCasselsTate.RootFiberCount
import Fpt.References.MilneCasselsTate.GeometricTwoBaseChange
import Fpt.References.MilneLocalEuler.PermutationSplittingOrder

/-! The places above a completion in the nonzero two-torsion fields
bound the order of the rational two-torsion over that completion. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneLocalEuler Fpt.EllipticGalois Fpt.Kummer Fpt.CharThree MulAction
open scoped AlgebraicCurve.Place
noncomputable section
attribute [local instance] Classical.decEq

private theorem rationalTwo_orbit_order {B : Type} [Field B] [CharP B 3]
    (W : WeierstrassCurve B) [W.IsElliptic] :
    2 * Nat.card (torsionTwo (Points W B)) =
      2 ^ Nat.card (orbitRel.Quotient Gal(SeparableClosure B/B) (NonzeroPoints (GeometricTwo W))) := by
  let V := GeometricTwo W
  let G := Gal(SeparableClosure B/B)
  let : NeZero (2 : SeparableClosure B) :=
    ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure B) 3 2).mp h; omega⟩
  have three := three_geometric_nonzero W
  let : Finite (NonzeroPoints V) := Nat.finite_of_card_ne_zero (three.trans_ne (by decide))
  let : Fintype (NonzeroPoints V) := Fintype.ofFinite _
  have count := (Nat.card_congr (permutationFixedEquiv G V three).toEquiv).symm.trans
    (Nat.card_congr (fixedFunctionsEquiv G (NonzeroPoints V)).toEquiv)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod] at count
  rw [Nat.card_congr (rationalTwoEquivFixed W)]
  exact count

variable {k K : Type} [Field k] [Field K] [CharP K 3] [Algebra k K]
    [AlgebraicCurve.HasPrincipalDivisors k K] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "X" => NonzeroPoints (GeometricTwo W)
local notation "Ω" => orbitRel.Quotient Gal(SeparableClosure K/K) X

theorem rationalTwo_le_root_places [∀ o : Ω, Algebra k (orbitField o)]
    [∀ o : Ω, IsScalarTower k K (orbitField o)] [∀ o : Ω, FiniteDimensional K (orbitField o)]
    [∀ o : Ω, AlgebraicCurve.HasPrincipalDivisors k (orbitField o)] (v : AlgebraicCurve.Place k K) :
    2 * Nat.card (torsionTwo (Points (W.map (algebraMap K v.adicCompletion)) v.adicCompletion)) ≤
      2 ^ Nat.card ((o : Ω) × v.fiber (orbitField o)) := by
  let B := v.adicCompletion
  let i := algebraMap K B
  let : CharP B 3 := charP_of_injective_ringHom i.injective 3
  let : Finite (GeometricTwo W) := Nat.finite_of_card_ne_zero ((geometricTwo_card W).trans_ne (by decide))
  let : Finite (GeometricTwo (W.map i)) :=
    Nat.finite_of_card_ne_zero ((geometricTwo_card (W.map i)).trans_ne (by decide))
  let e := AddEquiv.ofBijective (fieldTwo W i) (fieldTwo_bijective_of_char_three W i)
  let ne : X ≃ NonzeroPoints (GeometricTwo (W.map i)) := e.toEquiv.subtypeEquiv
    (fun x => not_congr e.map_eq_zero_iff.symm)
  rw [rationalTwo_orbit_order]
  apply Nat.pow_le_pow_right (by decide)
  apply local_orbits_card_le_root_fibers (fun o => stabilizer_isOpen _ o.out) v ne
  exact fun s x => Subtype.ext (fieldTwo_equivariant W i s x.val)

end
end Fpt.MilneCasselsTate
