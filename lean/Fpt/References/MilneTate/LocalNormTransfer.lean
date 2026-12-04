import Fpt.References.MilneTate.LocalNormTransferWitness
import Fpt.References.MilneTate.LocalHilbertPerfect

namespace Fpt.MilneTate
open Fpt.CompletedPlace Fpt.MilneLocalEuler
noncomputable section

/-- Every field extension of degree at most three at any place admits a pair
whose base-field Hilbert cup against the norm is nonzero. -/
theorem exists_nonzero_squareClassCup_norm {k : Type} [Field k] [CharP k 3] [Finite k]
    (P : Place k) (L : Type*) [Field L] [Algebra (FieldAt P) L] [FiniteDimensional (FieldAt P) L]
    (hdeg : Module.finrank (FieldAt P) L ≤ 3) :
    letI := neZero_two_at_place P (FieldAt P)
    ∃ (a : (FieldAt P)ˣ) (b : Lˣ),
      squareClassCup (FieldAt P) (QuotientGroup.mk a)
        (QuotientGroup.mk (Units.map (Algebra.norm (FieldAt P)) b)) ≠ 0 := by
  classical
  let K := FieldAt P
  letI : CharP K 3 := charP_of_injective_ringHom (inclusion P).injective 3
  letI := neZero_two_at_place P K
  exact exists_nonzero_squareClassCup_norm_of_nondegenerate K L hdeg
    (card_squareClasses_extension P K) (squareClassCup_nondegenerate_at_place P K).2

/-- The norm in the first cup slot, in the order used by character corestriction. -/
theorem exists_nonzero_norm_squareClassCup {k : Type} [Field k] [CharP k 3] [Finite k]
    (P : Place k) (L : Type*) [Field L] [Algebra (FieldAt P) L] [FiniteDimensional (FieldAt P) L]
    (hdeg : Module.finrank (FieldAt P) L ≤ 3) :
    letI := neZero_two_at_place P (FieldAt P)
    ∃ (a : (FieldAt P)ˣ) (b : Lˣ),
      squareClassCup (FieldAt P) (QuotientGroup.mk (Units.map (Algebra.norm (FieldAt P)) b))
        (QuotientGroup.mk a) ≠ 0 := by
  let K := FieldAt P
  letI : CharP K 3 := charP_of_injective_ringHom (inclusion P).injective 3
  letI := neZero_two_at_place P K
  exact exists_nonzero_pairing_norm K L hdeg (card_squareClasses_extension P K)
    (fun a b => squareClassCup K b a) (squareClassCup_nondegenerate_at_place P K).1

end
end Fpt.MilneTate
