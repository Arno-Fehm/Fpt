import Fpt.References.MilneTate.CupPermutation
import Fpt.References.MilneTate.CupTransfer
import Fpt.References.MilneTate.CupCharacters

/-! On a finite transitive permutation module the dot-product cup
is the corestriction of the cup of the two stabilizer characters.
This identifies the contribution of one orbit of geometric torsion points. -/
namespace Fpt.MilneTate
open Fpt.Kummer Fpt.PoonenStoll.Connecting Fpt.MilneLocalEuler.Shapiro MulAction
noncomputable section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
  [IsPretransitive G X] [Fintype X] (r : X)
local notation "H" => stabilizer G r

private theorem shapiro_representative (a : continuousHOne G (Functions X)) :
    QuotientAddGroup.mk' _ (inducedCocycle r (transitiveEquiv r a)) = a :=
  (transitiveEquiv r).injective (evaluate_induced r (transitiveEquiv r a))

/-- Shapiro's evaluation is compatible with the permutation cup and
degree-two corestriction. -/
theorem permutationCup_eq_corestriction (a b : continuousHOne G (Functions X)) :
    cup11 (permutationDot X) permutationDot_equivariant a b =
      stabilizerCorestriction r
        (characterCup (transitiveEquiv r a) (transitiveEquiv r b)) := by
  conv_lhs => rw [← shapiro_representative r a, ← shapiro_representative r b, cup11_mk]
  change QuotientAddGroup.mk' _ _ = QuotientAddGroup.mk' _ (traceTwoCocycles r _)
  apply congrArg
  apply Subtype.ext
  apply ContinuousMap.ext
  rintro ⟨g,h⟩
  rfl

end
end Fpt.MilneTate
