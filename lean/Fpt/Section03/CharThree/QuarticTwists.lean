import Fpt.Section03.CharThree.TwistTransport
import Fpt.Section03.CharThree.QuarticKummer

/-! Every pair of nonzero twists has a canonical identification of its
two-torsion cohomology taking one absolute quartic class to the other. -/
namespace Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
open Fpt.EllipticGalois Fpt.Kummer

variable {F : Type} [Field F] [CharP F 3]

theorem exists_twist_scale {t s : F} (ht : t≠0) (hs : s≠0) :
    ∃ u : SeparableClosure F, u≠0 ∧ algebraMap F (SeparableClosure F) s=u^2*algebraMap F (SeparableClosure F) t := by
  let L := SeparableClosure F
  have ht' : algebraMap F L t≠0 := (_root_.map_ne_zero _).2 ht
  have hs' : algebraMap F L s≠0 := (_root_.map_ne_zero _).2 hs
  let : NeZero (2:L) := ⟨fun h => by have := (CharP.cast_eq_zero_iff L 3 2).mp h; omega⟩
  obtain ⟨u,hu⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F L s/algebraMap F L t) 2
  have he := (eq_div_iff ht').mp hu
  exact ⟨u,fun hz => hs' (by rw [←he,hz]; simp),he.symm⟩

/-- The isomorphism on absolute two-torsion cohomology induced by
quadratic twisting, using an arbitrary square root in the separable closure. -/
def absoluteTwistHOneTwo {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) :
    HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a))) ≃+
      HOneTwo (geometricCoboundary (shortModel (s^2*a) (s^3*a))) :=
  let d := exists_twist_scale ht hs
  twistHOneTwo ha ht hs d.choose_spec.1 d.choose_spec.2

/-- The same canonical map is obtained with any square root of s/t. -/
theorem absoluteTwistHOneTwo_eq {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) {u : SeparableClosure F}
    (hu : u≠0) (hsu : algebraMap F (SeparableClosure F) s=u^2*algebraMap F (SeparableClosure F) t) :
    absoluteTwistHOneTwo ha ht hs=twistHOneTwo ha ht hs hu hsu :=
  twistHOneTwo_independent ha ht hs _ _ _ _

/-- Every quadratic twist preserves the distinguished absolute covering
class in the identified H¹ of the two-torsion module. -/
theorem absoluteTwistHOneTwo_branch {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) :
    absoluteTwistHOneTwo ha ht hs (absoluteBranchClass ha ht)=absoluteBranchClass ha hs := by
  obtain ⟨τ,hτ,⟨r⟩⟩ := exists_branch_data (t:=t) ha
  obtain ⟨η,hη,⟨r'⟩⟩ := exists_branch_data (t:=s) ha
  obtain ⟨u,hu,hsu⟩ := exists_twist_scale ht hs
  rw [absoluteTwistHOneTwo_eq ha ht hs hu hsu,absoluteBranchClass_eq ha ht hτ r,
    absoluteBranchClass_eq ha hs hη r']
  exact twistHOneTwo_branchClass ha ht hs hu hsu hτ hη r r'

end
end Fpt.CharThree
