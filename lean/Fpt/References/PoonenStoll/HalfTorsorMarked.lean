import Fpt.References.PoonenStoll.HalfTorsorScalar
import Fpt.References.PoonenStoll.HalfTorsorPlacePullback
import Fpt.References.PoonenStoll.AngularTwisted
import Fpt.References.MilneTate.CupElliptic

/-! A multiple of the doubled torsor with two-torsion representative
determines a global scalar cocycle and the deck character of its function lift. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.Kummer Fpt.EllipticGalois Fpt.MilneTate EllipticFunction Connecting
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [CharP K 3] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)
local notation "A" => Points W Ks
local notation "V" => (W.toAffine⁄Ks)
local notation "F" => WeierstrassCurve.Affine.FunctionField (W.toAffine⁄Ks)
local instance : (V).IsElliptic := inferInstanceAs (W.map (algebraMap K Ks)).IsElliptic
local instance : IsAddKleinFour (torsionTwo (Points W (SeparableClosure K))) := geometricKlein W

omit [CharP K 3] [W.IsElliptic] in
private theorem baseChangeSelf_eq (P : A) : Point.equivBaseChangeSelf (V).toAffine P = P := by
  cases P with
  | zero => exact (Point.equivBaseChangeSelf (V).toAffine).map_zero
  | some _ _ h => rw [Point.equivBaseChangeSelf_some]

/-- The marked cocycle is the character of the function lift on the
half-torsor, and the lift's differential is a cocycle of global constants. -/
theorem exists_marked_scalar_differential
    (z : cocycles G A) (w : torsionTwo (cocycles G A)) (m : ℕ) (mark : m • (2 • z) = w.val)
    (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
    (t : TorsorCoordinates W z) :
    ∃ (f : C(G, Brauer.FunctionFieldAction.Functions (K := K) (L := F) t.functions))
      (u : twoCocycles G (Brauer.Scalars K)),
      (∀ g h, Brauer.FunctionFieldAction.constants (K := K) (L := F) t.functions (u.val (g,h)) =
        (differential f).val (g,h)) ∧
      ∀ (h : G) (S : torsionTwo A),
        translateFunction V S.val (f h).toMul.val =
          algebraMap Ks F ((muTwoSign Ks
            (weilTwo (torsionTwo A) S ((torsionCocyclesEquiv G A w).val h))).toMul : Ks) *
              (show F from (f h).toMul.val) := by
  let _ : NeZero (2 : Ks) := ⟨fun h => by have := (CharP.cast_eq_zero_iff Ks 3 2).mp h; omega⟩
  let four : Nat.card (torsionTwo A) = 4 := IsAddKleinFour.card_four
  let D := Divisor.divisionPullbackDiagonal twice four z m
  have principal (g : G) : Divisor.abelMap z (D.val g) = 0 := by
    apply Divisor.abelMap_divisionPullbackDiagonal
    rw [mark]
    exact ((torsionCocyclesEquiv G A w).val g).property
  obtain ⟨f, u, f_class, hu⟩ := exists_scalar_differential W t D principal
  refine ⟨f, u, hu, ?_⟩
  intro h S
  let b := m • (Divisor.lift (2 • z)).val h
  let T := (torsionCocyclesEquiv G A w).val h
  have hT : Divisor.abelMap (2 • z) b = T.val := by
    change Divisor.abelMap (2 • z) (m • (Divisor.lift (2 • z)).val h) = w.val.val h
    rw [map_nsmul, Divisor.abelMap_lift]
    exact congrArg (fun v : cocycles G A => v.val h) mark
  have hf : (PrincipalDivisors.divisorIdeal (V).toAffine (D.val h).val).toMul =
      toPrincipalIdeal (V).toAffine.CoordinateRing F (f h).toMul := by
    let E : (FreeAbelianGroup.lift (id : A → A)).ker := ⟨(D.val h).val, principal h⟩
    exact (PrincipalDivisors.functionClass_eq_mk (V).toAffine E _).mp
      (congrArg Additive.toMul (f_class h).symm)
  have twice' : Function.Surjective (nsmulAddMonoidHom (α := (V).toAffine.Point) 2) := twice
  letI pointTopology : TopologicalSpace (V).toAffine.Point := inferInstanceAs (TopologicalSpace A)
  letI pointGroup : IsTopologicalAddGroup (V).toAffine.Point := inferInstanceAs (IsTopologicalAddGroup A)
  letI pointAction : DistribMulAction G (V).toAffine.Point := inferInstanceAs (DistribMulAction G A)
  have pointKlein : IsAddKleinFour (torsionTwo (V).toAffine.Point) := geometricKlein W
  let z' : cocycles G (V).toAffine.Point := z
  let b' : Divisor.degreeZero (2 • z') := b
  let S' : torsionTwo (V).toAffine.Point := S
  let T' : torsionTwo (V).toAffine.Point := T
  have hT' : Divisor.abelMap (2 • z') b' = T'.val := hT
  have hf' : (PrincipalDivisors.divisorIdeal (V).toAffine
        (Divisor.divisionPullback twice' four z' b'.val)).toMul =
      toPrincipalIdeal (V).toAffine.CoordinateRing F (f h).toMul := hf
  have hsign := PrincipalDivisors.translate_divisionPullback_of_decidableEq («G» := G)
    V twice' four z' b' S' T' hT' hf'
  exact (congrArg (fun P => translateFunction V P (f h).toMul.val)
    (baseChangeSelf_eq W S.val).symm).trans hsign

end
end Fpt.PoonenStoll.HomogeneousSpace
