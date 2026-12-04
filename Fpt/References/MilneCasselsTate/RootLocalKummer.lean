import Fpt.References.MilneCasselsTate.RootLocalSquare
import Fpt.References.MilneCasselsTate.PermutationLocalLift
import Fpt.References.MilneCasselsTate.GeometricTwoBaseChange
import Fpt.References.MilneConstant.LocalPlaces

/-! Compatibility of the root-field square classes of an elliptic H¹ class
with completions, for every orbit and every place above a base place. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro Fpt.MilneSelmer Fpt.MilneConstant
open Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace MulAction
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 20000

variable {K B D : Type} [Field K] [CharP K 3] [Field B] [Field D]
    (W : WeierstrassCurve K) [W.IsElliptic]
local notation "G" => Galois K
local notation "V" => GeometricTwo W
local notation "X" => NonzeroPoints V
private local instance : NeZero (2 : SeparableClosure K) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure K) 3 2).mp h; omega⟩
private local instance : Finite X := Nat.finite_of_card_ne_zero
  ((three_geometric_nonzero W).trans_ne (by decide : (3 : ℕ) ≠ 0))
private local instance : Fintype X := Fintype.ofFinite _

private theorem square_at_extension (r : X) (i : K →+* B) (j : B →+* D) (u : rootField W r →+* D)
    (comm : ∀ t, j (i t) = u (algebraMap K (rootField W r) t))
    (z : cocycles G V) (loc : (fieldLocalisation W i).hOneTwo (ellipticClass W z) = 0)
    (a : (rootField W r)ˣ) (ha : QuotientGroup.mk a = ellipticRootClasses W (ellipticClass W z) r) :
    ∃ b : D, b^2 = u (a : rootField W r) := by
  obtain ⟨v, hv⟩ := local_principal_of_fieldTwo_zero W i z loc
  obtain ⟨c, hc, principal⟩ := exists_permutation_local_lift (three_geometric_nonzero W)
    (fieldRestriction i) z v hv
  apply rootSquare_isSquare_of_coboundary c r i j u comm principal a
  apply ha.trans
  apply congrArg (openSubgroupSquareClassEquiv _ (stabilizer_isOpen G r))
  exact (congrArg (fun t => stabilizerCharacters (three_geometric_nonzero W) t r)
    (classToContinuous W z)).trans (hc r)

theorem rootSquareClass_local (r : X) (i : K →+* B) (j : B →+* D) (u : rootField W r →+* D)
    (comm : ∀ t, j (i t) = u (algebraMap K (rootField W r) t))
    (x : HOneTwo (geometricCoboundary W)) (loc : (fieldLocalisation W i).hOneTwo x = 0)
    (a : (rootField W r)ˣ) (ha : QuotientGroup.mk a = ellipticRootClasses W x r) :
    ∃ b : D, b^2 = u (a : rootField W r) := by
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective (coboundary G V).range
    (hOneTwoEquivContinuous G (Points W (SeparableClosure K)) x)
  have eq : ellipticClass W z = x := (hOneTwoEquivContinuous G (Points W (SeparableClosure K))).injective
    ((classToContinuous W z).trans hz)
  subst x
  exact square_at_extension W r i j u comm z loc a ha

variable {k : Type} [Field k] [CharP k 3]

theorem rootSquareClass_at_place (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (r : NonzeroPoints (GeometricTwo E)) [Algebra k (rootField E r)]
    [IsScalarTower k (RatFunc k) (rootField E r)] (w : AlgebraicCurve.Place k (rootField E r))
    (x : HOneTwo (geometricCoboundary E))
    (loc : (fieldLocalisation E (inclusion (basePlace w))).hOneTwo x = 0)
    (a : (rootField E r)ˣ) (ha : QuotientGroup.mk a = ellipticRootClasses E x r) :
    ∃ b : w.adicCompletion, b^2 = algebraMap (rootField E r) w.adicCompletion (a : rootField E r) :=
  rootSquareClass_local E r (inclusion (basePlace w)) (completionExtension w) _
    (completionExtension_inclusion w) x loc a ha

end
end Fpt.MilneCasselsTate
