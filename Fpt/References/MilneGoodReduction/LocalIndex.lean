import Fpt.References.MilneGoodReduction.KummerIndex
import Fpt.References.MilneGoodReduction.GeometricHalving
import Fpt.Section03.CharThree.LocalQuotient
import Fpt.Section03.General.EllipticLocalisation
import Fpt.Section03.General.LocalResidue

/-! The local Kummer subgroup at a good place contains at least as many
elements as the rational two-torsion. We compare the actual Kummer kernel
with rational points modulo two, and then use the finite image of reduction. -/
namespace Fpt.MilneGoodReduction
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace Fpt.EllipticReduction
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

/-- In characteristic three the Kummer map identifies the actual rational
point quotient with the kernel of forgetting two-torsion coefficients. -/
def rationalModTwoEquivKummer {K : Type} [Field K] [CharP K 3]
    (E : WeierstrassCurve K) [E.IsElliptic] :
    modTwo (Points E K) ≃+ (forget (geometricCoboundary E)).ker :=
  kummerQuotientEquiv (geometricCoboundary E) (rationalEquivFixed E (SeparableClosure K)) (geometric_doubling E)

/-- At a finite place the residue field and the image of the good-reduction
homomorphism are finite. Injectivity on rational two-torsion gives the
lower bound needed to compare the Kummer and unramified subgroups. -/
theorem card_rationalTwo_le_kummer {k : Type} [Field k] [CharP k 3] [Finite k]
    (ν : FinitePlace k) (E : WeierstrassCurve (FieldAt (some ν : Place k)))
    [E.IsElliptic] [E.HasGoodReduction (integers (FieldAt (some ν : Place k)))]
    (injective_on_two : ∀ T : E.toAffine.Point, 2 • T = 0 →
      reductionHom (integers (FieldAt (some ν : Place k))) E T = 0 → T = 0)
    [Finite (forget (geometricCoboundary E)).ker] :
    Nat.card (torsionTwo (Points E (FieldAt (some ν : Place k)))) ≤
      Nat.card (forget (geometricCoboundary E)).ker := by
  let P : Place k := some ν
  let K := FieldAt P
  let O := integers K
  let : CharP K 3 := charP_of_injective_ringHom (inclusion P).injective 3
  let : Finite (IsLocalRing.ResidueField O) := finite_completed_residue ν
  let : Finite (E.reduction O).toAffine.Point := Fpt.CharThree.finite_points_over_finite_field (E.reduction O)
  let e := rationalModTwoEquivKummer E
  let : Finite (modTwo (Points E K)) := Finite.of_injective e e.injective
  let red : Points E K →+ (E.reduction O).toAffine.Point := reductionHom O E
  exact (card_twoTorsion_le_modTwo red injective_on_two).trans_eq (Nat.card_congr e.toEquiv)

end
end Fpt.MilneGoodReduction
