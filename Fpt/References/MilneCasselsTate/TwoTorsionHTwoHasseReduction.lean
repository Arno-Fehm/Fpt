import Fpt.References.MilneCasselsTate.RootLocalBrauer
import Fpt.References.MilneCasselsTate.RootBrauerDetection
import Mathlib.NumberTheory.FunctionField

/-! The everywhere locally trivial subgroup of H²(k(T),E[2]) vanishes.
In particular a locally trivial genus-one class admits a global half in
the Weil–Châtelet group. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.MilneConstant
open Fpt.MilneLocalEuler Fpt.MilneSelmer MulAction
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {k : Type} [Field k] [CharP k 3] [Finite k]

/-- Completions detect scalar Brauer classes on every finite extension of k(T). -/
abbrev FunctionFieldBrauerDetection (k : Type) [Field k] : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] [Algebra (RatFunc k) L]
      [IsScalarTower k (RatFunc k) L] [FunctionField k L] (c : Fpt.PoonenStoll.Brauer.Group L),
      (∀ w : AlgebraicCurve.Place k L, Fpt.PoonenStoll.Brauer.restriction (algebraMap L w.adicCompletion) c = 0) → c = 0

/-- Restriction to every completed place detects a class in H²(k(T),E[2]). -/
theorem twoTorsionHTwoHasse_of_brauer
    (scalarHasse : FunctionFieldBrauerDetection k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (z : torsionHTwo (Galois (RatFunc k)) (Points E (SeparableClosure (RatFunc k))) 2)
    (loc : ∀ p : Place k, restrictKummerObstruction E (inclusion p) 2 z = 0) : z = 0 := by
  apply rootBrauerClasses_detect E z
  intro r
  let L := rootField E r
  let : Algebra k L := ((algebraMap (RatFunc k) L).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq' rfl
  let : FunctionField k L := Shapiro.finite_fixedField _ (stabilizer_isOpen (Galois (RatFunc k)) r)
  apply Subtype.ext
  exact scalarHasse L (rootBrauerClass E r z).val
    (fun w => rootBrauerClass_local E r w z loc)

theorem shaTorsionHTwo_subsingleton_of_brauer (scalarHasse : FunctionFieldBrauerDetection k) (a b : RatFunc k) (ha : a ≠ 0) :
    Subsingleton (shaTorsionHTwo a b 1) := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  have zero (u : shaTorsionHTwo a b 1) : u.val = 0 := by
    apply twoTorsionHTwoHasse_of_brauer scalarHasse (shortModel a b)
    exact fun p => AddSubgroup.mem_iInf.mp u.property p
  exact ⟨fun u v => Subtype.ext ((zero u).trans (zero v).symm)⟩

/-- Every everywhere locally trivial Weil–Châtelet class is divisible by two
in the ambient Weil–Châtelet group. -/
theorem sha_divisible_by_two_of_brauer (scalarHasse : FunctionFieldBrauerDetection k) (a b : RatFunc k) (ha : a ≠ 0) (x : shaGroup a b) :
    ∃ y : HOne (geometricCoboundary (shortModel a b)), (2 : ℕ) • y = x.val := by
  let := shaTorsionHTwo_subsingleton_of_brauer scalarHasse a b ha
  simpa only [pow_one] using (shaKummerObstruction_eq_zero_iff a b ha 1 x).mp (Subsingleton.elim _ _)

end
end Fpt.MilneCasselsTate
