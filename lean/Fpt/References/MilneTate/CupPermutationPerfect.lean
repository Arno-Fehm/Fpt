import Fpt.References.MilneTate.CupPermutationHOne
import Fpt.References.MilneTate.CupFieldNatural
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Over a field where H¹(E[2]) is finite, separation by the permutation
cup gives bijectivity of the elliptic Tate pairing with its linear dual. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.PoonenStoll.Connecting Fpt.MilneDuality Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharP K 3]
local notation "S" => SeparableClosure K
local notation "G" => Gal(S/K)

theorem pairing_bijective_of_permutation (E : WeierstrassCurve K) [E.IsElliptic]
    [Finite (curveH E)] [Fintype (NonzeroPoints (GeometricTwo E))] (inv : hTwo G MuTwo →+ ZMod 2)
    (sep : ∀ u : continuousHOne G (Functions (NonzeroPoints (GeometricTwo E))),
      (∀ v, inv (cup11 (permutationDot _) permutationDot_equivariant u v) = 0) → u = 0) :
    Function.Bijective (pairingOfInvariant inv E) := by
  let : NeZero (2:S) := ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩
  let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
  let : FiniteDimensional (ZMod 2) (curveH E) := Module.Finite.of_finite
  let e := hOneTwoEquivContinuous G (Points E S)
  let B := pairingOfInvariant inv E
  have radical (x : curveH E) (hx : ∀ y, B x y = 0) : x = 0 := by
    apply e.injective
    rw [map_zero]
    apply weilCup_radical_zero_of_permutation (three_geometric_nonzero E) inv sep
    intro y
    obtain ⟨y,rfl⟩ := e.surjective y
    have hh := hx y
    change inv (ellipticCup E x y) = 0 at hh
    change inv (twoCup G (Points E S) x y) = 0
    simpa only [ellipticCup,dif_pos (inferInstance : E.IsElliptic)] using hh
  have hi : Function.Injective B := by
    intro x y he
    apply sub_eq_zero.mp
    apply radical
    intro v
    rw [map_sub,LinearMap.sub_apply,he,sub_self]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K:=ZMod 2) (V:=curveH E)).symm).mp hi⟩

end
end Fpt.MilneTate
