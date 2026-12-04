import Fpt.References.MilneCasselsTate.RootBrauerClasses
import Fpt.References.MilneCasselsTate.RootLocalGalois
import Fpt.References.MilneCasselsTate.ScalarConjugateRestriction
import Fpt.References.MilneCasselsTate.ScalarStabilizerRestriction
import Fpt.References.MilneCasselsTate.GeometricTwoBaseChange
import Fpt.References.MilneCasselsTate.KummerFieldTwoRestriction
import Fpt.References.MilneConstant.LocalPlaces
import Fpt.References.MilneTate.CupLocalisation

/-! A locally trivial H² class of elliptic two-torsion gives an everywhere
locally trivial Brauer class on each of the fields of the nonidentity points. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.MilneConstant Fpt.EllipticGalois Fpt.MilneSelmer Fpt.MilneLocalEuler Fpt.CharThree
open Fpt.MilneTate Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.CompletedPlace MulAction
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

variable {K B D : Type} [Field K] [CharP K 3] [Field B] [Field D]
  (W : WeierstrassCurve K) [W.IsElliptic]
local notation "A" => Points W (SeparableClosure K)
local notation "V" => GeometricTwo W

private local instance nonzeroTwo {F : Type} [Field F] [CharP F 3] : NeZero (2 : SeparableClosure F) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure F) 3 2).mp h; omega⟩

private local instance pointsFinite : Finite (NonzeroPoints V) :=
  Nat.finite_of_card_ne_zero ((three_geometric_nonzero W).trans_ne (by decide))
private local instance pointsFintype : Fintype (NonzeroPoints V) := Fintype.ofFinite _

private theorem rootDecomposition_invariant (r : NonzeroPoints V) (u : rootField W r →+* D)
    (h : Galois D) (v : V) :
    torsionSignAt (three_geometric_nonzero W) r
        (rootDecomposition (stabilizer (Galois K) r) (stabilizer_isOpen (Galois K) r) u h • v) =
      torsionSignAt (three_geometric_nonzero W) r v :=
  torsionSignAt_invariant (three_geometric_nonzero W) r
    ((stabilizerAbsoluteGaloisEquiv _ (stabilizer_isOpen (Galois K) r)).symm (fieldRestriction u h)) v

private def rootLocalComponent (r : NonzeroPoints V) (u : rootField W r →+* D) :
    hTwo (Galois K) V →+ hTwo (Galois D) MuTwo :=
  localPermutationSign (three_geometric_nonzero W) r
    (stabilizerAbsoluteGaloisEquiv _ (stabilizer_isOpen (Galois K) r)) (fieldRestriction u)

private theorem rootLocalComponent_zero (r : NonzeroPoints V) (i : K →+* B) (j : B →+* D)
    (u : rootField W r →+* D) (comm : ∀ t, j (i t) = u (algebraMap K (rootField W r) t))
    (z : torsionHTwo (Galois K) A 2) (loc : restrictKummerObstruction W i 2 z = 0) :
    rootLocalComponent W r u ((torsionHTwoEquiv (Galois K) A 2) z) = 0 := by
  let e := AddEquiv.ofBijective (fieldTwo W i) (fieldTwo_bijective_of_char_three W i)
  obtain ⟨s,hs⟩ := rootDecomposition_conjugate _ (stabilizer_isOpen (Galois K) r) i j u comm
  exact scalar_pullback_zero_of_local (fieldRestriction i) (fieldRestriction j)
    (rootDecomposition _ (stabilizer_isOpen (Galois K) r) u) e (fieldTwo_equivariant W i)
    (torsionSignAt (three_geometric_nonzero W) r) (rootDecomposition_invariant W r u) s hs
    ((torsionHTwoEquiv (Galois K) A 2) z) ((restrict_fieldTwo W i z).trans (by rw [loc,map_zero]))

private theorem restrict_rootSignClass (r : NonzeroPoints V) (u : rootField W r →+* D)
    (z : torsionHTwo (Galois K) A 2) :
    restrictMuTwo (fieldRestriction u) (rootSignClass W r z) =
      rootLocalComponent W r u ((torsionHTwoEquiv (Galois K) A 2) z) := by
  exact restrict_permutationSignVia (three_geometric_nonzero W) r
    (stabilizerAbsoluteGaloisEquiv _ (stabilizer_isOpen (Galois K) r)) (fieldRestriction u)
    (torsionHTwoEquiv (Galois K) A 2).toAddMonoidHom z

/-- Local triviality of the elliptic class implies triviality of its root
Brauer class after every compatible further field extension. -/
theorem rootBrauerClass_restrict_zero (r : NonzeroPoints V) (i : K →+* B) (j : B →+* D)
    (u : rootField W r →+* D) (comm : ∀ t, j (i t) = u (algebraMap K (rootField W r) t))
    (z : torsionHTwo (Galois K) A 2) (loc : restrictKummerObstruction W i 2 z = 0) :
    Brauer.restriction u (rootBrauerClass W r z).val = 0 := by
  have hz := (restrict_rootSignClass W r u z).trans (rootLocalComponent_zero W r i j u comm z loc)
  exact (signToBrauer_restriction u (rootSignClass W r z)).symm.trans
    ((congrArg (signToBrauer D) hz).trans (map_zero _))

variable {k : Type} [Field k] [CharP k 3]

/-- At each place of each root field, including above infinity, the image of
an everywhere locally trivial elliptic class vanishes in the completed Brauer group. -/
theorem rootBrauerClass_local (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (r : NonzeroPoints (GeometricTwo E)) [Algebra k (rootField E r)]
    [IsScalarTower k (RatFunc k) (rootField E r)] (w : AlgebraicCurve.Place k (rootField E r))
    (z : torsionHTwo (Galois (RatFunc k)) (Points E (SeparableClosure (RatFunc k))) 2)
    (loc : ∀ p : Place k, restrictKummerObstruction E (inclusion p) 2 z = 0) :
    Brauer.restriction (algebraMap (rootField E r) w.adicCompletion) (rootBrauerClass E r z).val = 0 :=
  rootBrauerClass_restrict_zero E r (inclusion (basePlace w)) (completionExtension w) _
    (completionExtension_inclusion w) z (loc _)

end
end Fpt.MilneCasselsTate
