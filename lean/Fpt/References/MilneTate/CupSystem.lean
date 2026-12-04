import Fpt.References.MilneTate.CupReciprocity
import Fpt.References.MilneTate.KummerDimension

/-! Assembly of the Tate pairing on the groups of the manuscript
from local nondegeneracy, local Kummer isotropy, and the same Brauer
reciprocity law used for the Cassels–Tate pairing. -/
namespace Fpt.MilneTate
open Fpt.MilneDuality Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
variable {k : Type} [Field k] [CharP k 3] [Finite k]

def tateSystemOfBrauer (r : ReciprocityData k)
    (perfect : ∀ p : Place k, FieldPerfect (placePairings r p))
    (isotropic : ∀ (p : Place k) (E : WeierstrassCurve (CompletedPlace.FieldAt p)), E.IsElliptic →
      ∀ x ∈ curveKummer E, ∀ z ∈ curveKummer E, placePairings r p E x z = 0) : TateSystem k where
  pairing := placePairings r
  perfect := perfect
  self_orthogonal p := fieldOrthogonal_of_kummer_isotropic p _ (perfect p) (isotropic p)
  naturality := placePairings_natural r
  reciprocity := globalReciprocity_of_brauer r

end
end Fpt.MilneTate
