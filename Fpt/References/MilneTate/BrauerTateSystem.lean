import Fpt.References.MilneTate.CupSystem
import Fpt.References.MilneTate.LocalNormTransferPerfect
import Fpt.References.MilneTate.LocalNormTransfer

/-! Compatible Brauer invariants that are injective at each place
give the perfect pairings for the descent. The remaining geometric
condition can be stated on Brauer classes before applying an invariant. -/
namespace Fpt.MilneTate
open Fpt.CompletedPlace Fpt.MilneDuality Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
private local instance placeChar (p : Place k) : CharP (FieldAt p) 3 :=
  charP_of_injective_ringHom (inclusion p).injective 3

private theorem brauer_trace_zero {K : Type*} [Field K] [NeZero (2 : SeparableClosure K)]
    (v : Brauer.Group K →+ QModZ) (hv : Function.Injective v)
    {x : hTwo Gal(SeparableClosure K/K) MuTwo} (hx : invariantOnTwo v (signToBrauerTwo K x) = 0) : x = 0 := by
  have eq := halfClass_invariantOnTwo v (signToBrauerTwo K x)
  have vanish : v (signToBrauer K x) = 0 :=
    eq.symm.trans ((congrArg halfClass hx).trans (map_zero halfClass))
  exact signToBrauer_injective K ((hv (vanish.trans (map_zero v).symm)).trans (map_zero _).symm)

theorem fieldPerfect_of_injective_invariant (p : Place k) (v : Brauer.Group (FieldAt p) →+ QModZ)
    (hv : Function.Injective v) : FieldPerfect (pairingOfBrauerInvariant v) := by
  let K := FieldAt p
  letI := neZero_two_at_place p K
  let tr := (invariantOnTwo v).comp (signToBrauerTwo K)
  obtain ⟨a,b,hn⟩ := exists_nonzero_norm_squareClassCup p K (by simp [K])
  let ξ : Character Gal(SeparableClosure K/K) := Additive.ofMul (quadraticCharacterMap (S:=SeparableClosure K) a)
  let η : Character Gal(SeparableClosure K/K) := Additive.ofMul
    (quadraticCharacterMap (S:=SeparableClosure K) (Units.map (Algebra.norm K) b))
  have hw : tr (characterCup ξ η) ≠ 0 := fun h =>
    hn ((congrArg (signToBrauer K) (brauer_trace_zero v hv h)).trans (map_zero _))
  intro E hE
  letI := hE
  exact pairing_bijective_at_place p tr ⟨ξ,η,hw⟩ E

def tateSystemOfInjectiveInvariants (r : ReciprocityData k)
    (hinj : ∀ p, Function.Injective (r.invariant p))
    (isotropic : ∀ (p : Place k) (E : WeierstrassCurve (FieldAt p)), E.IsElliptic →
      ∀ x ∈ curveKummer E, ∀ y ∈ curveKummer E, ellipticBrauerCup E x y = 0) : TateSystem k :=
  tateSystemOfBrauer r (fun p => fieldPerfect_of_injective_invariant p _ (hinj p)) (by
    intro p E hE x hx y hy
    apply halfClass_injective
    change halfClass (pairingOfBrauerInvariant (r.invariant p) E x y) = _
    rw [halfClass_pairingOfBrauerInvariant,isotropic p E hE x hx y hy,map_zero,map_zero])

end
end Fpt.MilneTate
