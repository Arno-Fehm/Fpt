import Fpt.Section03.CharThree.QuarticPairFrobenius
import Fpt.Section03.CharThree.TwistAdmissibility
import Fpt.Section03.General.ChebotarevSelection

/-! Openness of the concrete cubic representations and the complete
auxiliary list for a Selmer-lowering prime, including the constant-field radical. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace Fpt.Multiquadratic Fpt.Rosen
attribute [local instance] Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

theorem cubicRestriction_open {F : Type} [Field F] [CharP F 3] {a : F} (ha : a≠0) :
    IsOpen ((cubicRestriction a ha).ker : Set Gal(SeparableClosure F/F)) := by
  let f := cubicResolvent a
  let S := SeparableClosure F
  let E := f.SplittingField
  let : Fact ((f.map (algebraMap F S)).Splits) := ⟨IsSepClosed.splits_codomain f (cubicResolvent_separable ha)⟩
  let j := IsScalarTower.toAlgHom F E S
  have ker : (cubicRestriction a ha).ker=j.fieldRange.fixingSubgroup :=
    AlgEquiv.ker_restrictNormalHom (F:=F) (K₁:=S) E
  rw [ker]
  let : FiniteDimensional F j.fieldRange :=
    Module.Finite.of_surjective j.equivFieldRange.toLinearMap j.equivFieldRange.surjective
  exact j.fieldRange.fixingSubgroup_isOpen

theorem radicalRestriction_open {F : Type} [Field F] (l : List (F×SeparableClosure F))
    (rad : ∀z∈l,z.2^2=algebraMap F _ z.1) :
    IsOpen ((restriction l rad).ker : Set Gal(SeparableClosure F/F)) := by
  let E := finiteRadicalField l rad
  rw [show (restriction l rad).ker=E.toIntermediateField.fixingSubgroup from E.toIntermediateField.restrictNormalHom_ker]
  exact E.toIntermediateField.fixingSubgroup_isOpen

variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "K" => RatFunc k
local notation "S" => SeparableClosure (RatFunc k)

theorem old_prime_radicals {P Q f : k[X]} (hP : Irreducible P) (hQ : Irreducible Q)
    (hmP : P.Monic) (hmQ : Q.Monic) (hf : f≠0) :
    ∃ (c : k) (_ : ¬IsSquare c) (l : List (K×S))
      (rad : ∀z∈l,(primePlace hP).valuation K z.1=1 ∧ (primePlace hQ).valuation K z.1=1 ∧
        z.2^2=algebraMap K S z.1),
      let s := restriction l (fun z hz => (rad z hz).2.2)
      DetectedPrime.RadicalDetected s (C c) ∧ ∀i : oldBadPrimes f P Q, DetectedPrime.RadicalDetected s i.val := by
  classical
  obtain ⟨c,ns⟩ := FiniteField.exists_nonsquare (F:=k) (by rw [ringChar.eq k 3]; decide)
  have hc : c≠0 := fun h => ns (h ▸ ⟨0,(zero_mul _).symm⟩)
  let I := Option (oldBadPrimes f P Q)
  let d : I → k[X] := fun i => i.elim (C c) Subtype.val
  let iK := algebraMap k[X] K
  let : NeZero (2:S) := ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩
  have roots (i : I) : ∃ x : S, x^2=algebraMap K S (iK (d i)) := IsSepClosed.exists_pow_nat_eq _ 2
  let entry (i : I) : K×S := (iK (d i),Classical.choose (roots i))
  let l := (Finset.univ : Finset I).toList.map entry
  have all (i : I) : entry i∈l := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  have unit (i : I) : iK (d i)∈auxiliaryUnits ((primePlace hP).valuation K) ((primePlace hQ).valuation K) := by
    cases i with
    | none => exact constant_auxiliary_unit hP hQ hc
    | some i =>
      obtain ⟨a,b⟩ := oldBadPrimes_unit hf hP hQ hmP hmQ i
      exact polynomial_auxiliary_unit hP hQ a b
  have rad (z : K×S) (hz : z∈l) : (primePlace hP).valuation K z.1=1 ∧
      (primePlace hQ).valuation K z.1=1 ∧ z.2^2=algebraMap K S z.1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨(unit i).1,(unit i).2,Classical.choose_spec (roots i)⟩
  let sqrtProof := fun z hz => (rad z hz).2.2
  let s := restriction l sqrtProof
  have detects (i : I) : DetectedPrime.RadicalDetected s (d i) := by
    refine ⟨(entry i).2,Classical.choose_spec (roots i),fun g hg => ?_⟩
    exact mem_stabilizer.mp ((restriction_eq_one l sqrtProof g).mp hg) (entry i) (all i)
  exact ⟨c,ns,l,rad,detects none,fun i => detects (some i)⟩

end
end Fpt.CharThree
