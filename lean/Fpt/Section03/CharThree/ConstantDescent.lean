import Fpt.Section03.CharThree.SelmerLine
import Fpt.Section03.General.PrimaryRestriction

/-! Descent of two-primary finiteness from a constant model. For a finite
Selmer group, only finiteness of the restriction image upstairs is needed. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois
attribute [local instance] Classical.decEq

private theorem finite_two_of_surjection {T H : Type*} [AddCommGroup T] [AddCommGroup H]
    (S : AddSubgroup H) [Finite T] (f : T →+ (S ⊓ torsionTwo H : AddSubgroup H))
    (hf : Function.Surjective f) : Finite (torsionTwo S) := by
  have := Finite.of_surjective f hf
  exact Finite.of_injective (fun x : torsionTwo S =>
    (⟨x.val.val,x.val.property,congrArg (fun s : S => s.val) x.property⟩ : (S ⊓ torsionTwo H : AddSubgroup H)))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : (S ⊓ torsionTwo H : AddSubgroup H) => z.val) e)))

private theorem finite_galois_cosets {F : Type} [Field F]
    (L : FiniteGaloisIntermediateField F (SeparableClosure F)) :
    Finite (Gal(SeparableClosure F/F) ⧸ L.fixingSubgroup) := by
  let f : Gal(SeparableClosure F/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have h : L.fixingSubgroup=f.ker := Subgroup.ext (fun σ => L.mem_fixingSubgroup_iff σ)
  rw [h]
  exact Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).symm.toEquiv

variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k

/-- Restriction of the locally trivial classes to the given finite normal
extension of k(T), computed on their actual continuous cocycles. -/
abbrev shaRestrictionImage (a b : F) (L : FiniteGaloisIntermediateField F (SeparableClosure F)) :=
  (shaGroup a b).map (restrictHOne L.fixingSubgroup)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- In the Selmer-line argument, finiteness of the global Selmer group and
of the restricted subgroup upstairs imply finiteness of two-primary Sha.
No finite generation of the group of rational points over L is required. -/
theorem finite_primarySha_of_restriction (a b : F) (ha : a≠0) [Finite (selmerGroup a b ha)]
    (L : FiniteGaloisIntermediateField F (SeparableClosure F)) [Finite (shaRestrictionImage a b L)] :
    Finite (primarySha a b) := by
  obtain ⟨_,obs,_,_,sur⟩ := elliptic_descent_exact a b ha
  have := finite_two_of_surjection (shaGroup a b) obs sur
  have := finite_galois_cosets L
  exact finite_primary_of_restriction L.fixingSubgroup (shaGroup a b)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Specialization to the actual finite Galois extension on which the short
curve becomes Y²=X³-X. Finiteness of its restricted classes is the input
from the constant-curve finiteness theorem. -/
theorem finite_primarySha_of_constant_image (a b : F) (ha : a≠0) [Finite (selmerGroup a b ha)]
    (upstairs : ∀ L : FiniteGaloisIntermediateField F (SeparableClosure F),
      (∃ C : WeierstrassCurve.VariableChange L,
        C • (shortModel a b).map (algebraMap F L)=constantModel L) → Finite (shaRestrictionImage a b L)) :
    Finite (primarySha a b) := by
  obtain ⟨L,C,hC⟩ := finite_galois_constant_model a b ha
  have : Finite (shaRestrictionImage a b L) := upstairs L ⟨C,hC⟩
  exact finite_primarySha_of_restriction a b ha L

end
end Fpt.CharThree
