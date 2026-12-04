import Fpt.Section03.CharThree.QuarticKummer
import Fpt.Section03.CharThree.QuarticLocalisation

/-! The global root class satisfies the actual local Kummer conditions. -/
namespace Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
open Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace

set_option synthInstance.maxHeartbeats 120000 in
/-- Points at every completion put the global two-covering in the two-Selmer
group defined by the actual restriction and local Kummer maps. -/
theorem absoluteBranchClass_mem_selmer_of_local_points {k : Type} [Field k] [CharP k 3]
    {a t : RatFunc k} (ha : a≠0) (ht : t≠0)
    (hsol : ∀ P : Place k, ∃ x y : FieldAt P, y^2=inclusion P t*(inclusion P a*x^4+x+1)) :
    absoluteBranchClass ha ht ∈ selmerGroup (t^2*a) (t^3*a) (mul_ne_zero (pow_ne_zero _ ht) ha) := by
  obtain ⟨τ,hτ,⟨r⟩⟩ := exists_branch_data (t:=t) ha
  have he := absoluteBranchClass_eq ha ht hτ r
  apply (mem_selmerGroup_iff_locally_trivial (t^2*a) (t^3*a) _ _).mpr
  intro P
  have hy := (hsol P).choose_spec.choose_spec
  let : CharP (FieldAt P) 3 := charP_of_injective_ringHom (inclusion P).injective 3
  let W := shortModel (t^2*a) (t^3*a)
  let f := (fieldLocalisation W (inclusion P)).hOne.comp (forget (geometricCoboundary W))
  exact (congrArg f he).trans (fieldLocalisation_branch_forget_of_point (inclusion P) ha ht hτ r hy)

end
end Fpt.CharThree
