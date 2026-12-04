import Fpt.References.MilneTate.Definitions
import Fpt.References.MilneTate.BrauerReciprocity
import Fpt.References.BrauerReciprocity.GlobalSum
import Fpt.Section03.CharThree.ArithmeticCohomology
import Fpt.Section03.General.SelmerSurgery
import Fpt.Section03.General.TorsionCohomology
import Fpt.Section03.General.TwoTorsionTransport
import Fpt.Section03.General.TransportInertia
import Fpt.Section03.General.AbsoluteInertia
import Fpt.Section03.General.FiniteRestriction
import Fpt.Section03.General.DVRComparison
import Fpt.References.MilneGoodReduction.LocalCondition
import Fpt.References.MilneLocalEuler.LocalOrder
import Fpt.References.MilneSelmer.Finiteness
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! J. S. Milne, *Arithmetic Duality Theorems*, second edition (2006),
https://jmilne.org/math/Books/ADTnot.pdf. The local completions, geometric cochains,
Kummer images, localization maps and Selmer group are the groups used in Fpt. -/
namespace Fpt.MilneDuality
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.CompletedPlace Fpt.EllipticGalois
attribute [local instance] Classical.decEq

variable {k : Type} [Field k]
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
variable [CharP k 3]

variable [Finite k]

/-- The local invariants for the Brauer group of k(T) are injective and
satisfy the finite-support sum formula (Brauer–Hasse–Noether). -/
theorem brauer_invariants_reciprocity (k : Type) [Field k] [Finite k] [CharP k 3] :
    ∃ r : PoonenStoll.HomogeneousSpace.ReciprocityData k,
      ∀ p, Function.Injective (r.invariant p) :=
  Fpt.BrauerReciprocity.rational_brauer_reciprocity

/-- The Tate system from the normalized Brauer invariants used for the Cassels–Tate pairing. -/
def tateSystem (k : Type) [Field k] [Finite k] [CharP k 3] : TateSystem k :=
  MilneTate.tateSystemOfBrauerReciprocity (BrauerReciprocity.normalizedReciprocity k) fun p => by
    rw [BrauerReciprocity.normalizedReciprocity_invariant]
    exact (MilneTate.BrauerLocal.placeInvariant p).injective

/-- Local Tate perfectness, naturality, Kummer self-orthogonality and the
global sum law for the elliptic two-Weil cup follow from Brauer reciprocity. -/
theorem tate_system_exists (k : Type) [Field k] [Finite k] [CharP k 3] : Nonempty (TateSystem k) :=
  ⟨tateSystem k⟩

section NormalizedPairing

private local instance placeChar (p : Place k) : CharP (FieldAt p) 3 :=
  charP_of_injective_ringHom (inclusion p).injective 3

/-- The arithmetic Tate pairing uses the normalized local Brauer invariant. -/
theorem tateSystem_pairing (p : Place k) (E : WeierstrassCurve (FieldAt p)) :
    (tateSystem k).pairing p E =
      MilneTate.pairingOfBrauerInvariant
        ((BrauerReciprocity.normalizedReciprocity k).invariant p) E :=
  rfl

/-- Viewed in `ℚ/ℤ`, the arithmetic Tate value is the normalized invariant
of the elliptic two-Weil cup. -/
theorem halfClass_tateSystem_pairing (p : Place k) (E : WeierstrassCurve (FieldAt p))
    (x y : curveH E) :
    MilneTate.halfClass ((tateSystem k).pairing p E x y) =
      (BrauerReciprocity.normalizedReciprocity k).invariant p (MilneTate.ellipticBrauerCup E x y) :=
  MilneTate.halfClass_pairingOfBrauerInvariant _ E x y

end NormalizedPairing

theorem tate_pairings (a b : RatFunc k) (ha : a≠0) :
    ∃ B : ∀ P, localH a b P →ₗ[ZMod 2] localH a b P →ₗ[ZMod 2] ZMod 2,
      Selmer.Reciprocity (localization a b) B ∧
      ∀ P y, (∀ z ∈ localKummer a b P, B P y z=0) ↔ y∈localKummer a b P := by
  let W := shortModel a b
  let : W.IsElliptic := shortModel_elliptic ha
  let t := tateSystem k
  exact ⟨fun P => t.pairing P (W.map (inclusion P)),t.reciprocity a b ha,
    fun P => t.self_orthogonal P (W.map (inclusion P)) inferInstance⟩

/-- Milne I.6.6–6.7, for multiplication by two over the global function field. -/
theorem finite_selmer (a b : RatFunc k) (ha : a≠0) : Finite (selmerGroup a b ha) := by
  exact MilneSelmer.finite_global_selmer a b ha

/-- Milne I.2.3 and I.2.9. For a self-dual two-torsion module in odd
residue characteristic the local Euler characteristic is one and the degree
zero and degree two cohomology groups are dual. -/
theorem localH_card (P : Place k) (E : WeierstrassCurve (FieldAt P)) (hE : E.IsElliptic) :
    Finite (curveH E) ∧ Nat.card (curveH E) = (Nat.card (torsionTwo (Points E (FieldAt P))))^2 := by
  let : E.IsElliptic := hE
  exact MilneLocalEuler.elliptic_localH_card P E

/-- Milne I.6.1 and I.3.8, for multiplication by two on a good-reduction
elliptic curve. Its Kummer image is the kernel of restriction to inertia. -/
theorem kummer_eq_unramified (ν : FinitePlace k)
    (E : WeierstrassCurve (FieldAt (some ν : Place k))) (hE : E.IsElliptic)
    [E.HasGoodReduction (integers (FieldAt (some ν : Place k)))] :
    ∀ c : curveH E, c∈curveKummer E ↔ TrivialOn (absoluteInertia ν) c := by
  let : E.IsElliptic := hE
  exact MilneGoodReduction.kummer_iff_unramified ν E

/-- At good reduction any equivariant identification of elliptic two-torsion
transports the old local condition to the new one. -/
theorem good_kummer_transport (ν : FinitePlace k)
    (E E' : WeierstrassCurve (FieldAt (some ν : Place k))) (hE : E.IsElliptic) (hE' : E'.IsElliptic)
    [E.HasGoodReduction (integers (FieldAt (some ν : Place k)))]
    [E'.HasGoodReduction (integers (FieldAt (some ν : Place k)))]
    (e : Points E (SeparableClosure (FieldAt (some ν : Place k))) ≃+ Points E' (SeparableClosure (FieldAt (some ν : Place k))))
    (he : EquivariantOnTwo (Γ:=Gal(SeparableClosure (FieldAt (some ν : Place k))/FieldAt (some ν : Place k))) e)
    (c : curveH E) : transportHOneTwo e he c∈curveKummer E' ↔ c∈curveKummer E := by
  exact (kummer_eq_unramified ν E' hE' (transportHOneTwo e he c)).trans
    ((trivialOn_transport (absoluteInertia ν) e he c).trans
      (kummer_eq_unramified ν E hE c).symm)

end
end Fpt.MilneDuality
