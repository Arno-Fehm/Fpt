import Fpt.References.MilneGoodReduction.FiniteTwoTorsion
import Fpt.References.MilneGoodReduction.ResidueGenerator
import Fpt.References.MilneGoodReduction.UnramifiedClasses

/-! The characteristic-three specialization of the unramified cardinality
bound for the concrete absolute inertia of each finite place. -/

namespace Fpt.MilneGoodReduction
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

private theorem finite_two_points {K L : Type*} [Field K] [Field L] [Algebra K L]
    [d : DecidableEq L] [NeZero (2 : L)] (W : WeierstrassCurve K) : Finite (torsionTwo (Points W L)) := by
  have hd : d = Classical.decEq L := Subsingleton.elim _ _
  subst d
  change Finite (torsionTwo ((W.toAffine⁄L).Point))
  exact finite_two_torsion (W.toAffine⁄L)

variable {k : Type} [Field k] [Finite k] [CharP k 3] (ν : FinitePlace k)
variable (W : WeierstrassCurve (Completion ν))

/-- The restriction kernel is finite and bounded by rational two-torsion
when absolute inertia acts trivially on the geometric two-torsion. -/
theorem finite_card_unramified_le
    (triv : ∀ h : absoluteInertia ν, ∀ v : torsionTwo (Points W (SeparableClosure (Completion ν))),
      h.val • v = v) :
    Finite {c : HOneTwo (geometricCoboundary W) // TrivialOn (absoluteInertia ν) c} ∧
      Nat.card {c : HOneTwo (geometricCoboundary W) // TrivialOn (absoluteInertia ν) c} ≤
        Nat.card (torsionTwo (Points W (Completion ν))) := by
  let S := SeparableClosure (Completion ν)
  letI : CharP (Completion ν) 3 := charP_of_injective_ringHom
    (inclusion (some ν : Place k)).injective 3
  letI : CharP S 3 := ((algebraMap (Completion ν) S).charP_iff_charP 3).mp inferInstance
  letI : NeZero (2:S) := ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩
  let : Finite (torsionTwo (Points W S)) := finite_two_points (L := S) W
  obtain ⟨g,hg⟩ := exists_generator_mod_inertia ν
  exact finite_card_unramified_le_of_generator W (absoluteInertia ν) g (fun π => hg _ π) triv

end
end Fpt.MilneGoodReduction
