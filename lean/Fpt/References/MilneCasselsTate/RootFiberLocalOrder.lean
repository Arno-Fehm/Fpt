import Fpt.References.MilneCasselsTate.RootFiberTorsion
import Fpt.References.MilneConstant.LocalPlaces
import Fpt.References.MilneLocalEuler.LocalOrder
import Fpt.Section03.General.ReductionBaseChange

/-! A bound for the manuscript's local cohomology group, in terms of
the number of places above the given place in the root fields. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.MilneTate Fpt.MilneLocalEuler Fpt.CompletedPlace Fpt.EllipticGalois
open Fpt.EllipticReduction MulAction IsDedekindDomain
open scoped AlgebraicCurve.Place
noncomputable section
attribute [local instance] Classical.decEq

private theorem rationalTwo_card_transport {F B D : Type} [Field F] [Field B] [Field D]
    (W : WeierstrassCurve F) (i : F →+* B) (j : F →+* D) (e : B ≃+* D)
    (comm : ∀ t, e (i t) = j t) :
    Nat.card (torsionTwo (Points (W.map i) B)) = Nat.card (torsionTwo (Points (W.map j) D)) := by
  have eq : (W.map i).map e.toRingHom = W.map j := by
    rw [WeierstrassCurve.map_map, show e.toRingHom.comp i = j from RingHom.ext comm]
  let f : Points (W.map i) B ≃+ Points (W.map j) D :=
    (AddEquiv.ofBijective _ (pointMap_bijective e (W.map i))).trans (pointCongr eq)
  apply Nat.card_congr (f.toEquiv.subtypeEquiv _)
  intro x
  change (2 : ℕ) • x = 0 ↔ (2 : ℕ) • f x = 0
  rw [← map_nsmul, f.map_eq_zero_iff]

variable {k : Type} [Field k] [CharP k 3] [Finite k] (W : WeierstrassCurve (RatFunc k)) [W.IsElliptic]
local notation "F" => RatFunc k
local notation "Ω" => orbitRel.Quotient Gal(SeparableClosure F/F) (NonzeroPoints (GeometricTwo W))

theorem four_mul_localH_le_root_places [AlgebraicCurve.HasPrincipalDivisors k F] [∀ o : Ω, Algebra k (orbitField o)]
    [∀ o : Ω, IsScalarTower k F (orbitField o)] [∀ o : Ω, FiniteDimensional F (orbitField o)]
    [∀ o : Ω, AlgebraicCurve.HasPrincipalDivisors k (orbitField o)] (p : Place k) :
    4 * Nat.card (HOneTwo (geometricCoboundary (W.map (inclusion p)))) ≤
      (2 ^ Nat.card ((o : Ω) × (curvePlace k p).fiber (orbitField o))) ^ 2 := by
  let v := curvePlace k p
  let e : FieldAt p ≃+* v.adicCompletion :=
    (curvePlaceCompletion k p).trans (HeightOneSpectrum.adicCompletion.equiv F (curvePlace k p).heightOneSpectrum).symm
  have same := rationalTwo_card_transport W (inclusion p) (algebraMap F v.adicCompletion) e
    (fun t => by
      change (HeightOneSpectrum.adicCompletion.equiv F (curvePlace k p).heightOneSpectrum).symm
        (curvePlaceCompletion k p (inclusion p t)) = _
      rw [curvePlaceCompletion_inclusion]
      rfl)
  have h := rationalTwo_le_root_places W v
  rw [← same] at h
  rw [(elliptic_localH_card p (W.map (inclusion p))).2]
  simpa only [mul_pow, Nat.reducePow] using Nat.pow_le_pow_left h 2

/-- Multiply the local bounds over a finite set of places, including infinity
when it belongs to the set. The exponent counts all places over the set with
their root fields distinguished. -/
theorem finite_localH_le_root_places [AlgebraicCurve.HasPrincipalDivisors k F]
    [∀ o : Ω, Algebra k (orbitField o)] [∀ o : Ω, IsScalarTower k F (orbitField o)]
    [∀ o : Ω, FiniteDimensional F (orbitField o)]
    [∀ o : Ω, AlgebraicCurve.HasPrincipalDivisors k (orbitField o)] (S : Finset (Place k)) :
    4 ^ S.card * Nat.card (∀ p : S, HOneTwo (geometricCoboundary (W.map (inclusion p.val)))) ≤
      (2 ^ ∑ p : S, Nat.card ((o : Ω) × (curvePlace k p.val).fiber (orbitField o))) ^ 2 := by
  let order (p : S) := Nat.card (HOneTwo (geometricCoboundary (W.map (inclusion p.val))))
  let places (p : S) := Nat.card ((o : Ω) × (curvePlace k p.val).fiber (orbitField o))
  rw [Nat.card_pi]
  calc
    4 ^ S.card * ∏ p : S, order p = ∏ p : S, (4 * order p) := by simp [Finset.prod_mul_distrib]
    _ ≤ ∏ p : S, (2 ^ places p) ^ 2 :=
      Finset.prod_le_prod' (fun p _ => four_mul_localH_le_root_places W p.val)
    _ = (2 ^ ∑ p : S, places p) ^ 2 := by rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum]

end
end Fpt.MilneCasselsTate
