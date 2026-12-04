import Fpt.References.MilneGoodReduction.LocalCondition

/-! At a finite place of good reduction the two inequalities used to
identify the unramified Kummer condition also give the exact index. -/
namespace Fpt.MilneTate
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace Fpt.MilneGoodReduction
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

/-- This good-reduction index calculation also applies to ordinary elliptic curves. -/
theorem good_localKummer_card {k : Type} [Field k] [CharP k 3] [Finite k]
    (ν : FinitePlace k) (E : WeierstrassCurve (FieldAt (some ν : Place k)))
    [E.IsElliptic] [E.HasGoodReduction (integers (FieldAt (some ν : Place k)))] :
    Nat.card (forget (geometricCoboundary E)).ker =
      Nat.card (torsionTwo (Points E (FieldAt (some ν : Place k)))) := by
  let K := FieldAt (some ν : Place k)
  let d := geometricCoboundary E
  let U := {c : HOneTwo d // TrivialOn (absoluteInertia ν) c}
  have fixes := @absoluteInertia_fixes_two k _ _ _ ν E ‹E.HasGoodReduction (integers K)›
  have bounds := @finite_card_unramified_le k _ _ _ ν E fixes
  let : Finite U := bounds.1
  let i (x : (forget d).ker) : U := ⟨x.val, kummer_trivial_on_inertia ν E x.val x.property⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun u : U => u.val) h)
  let : Finite (forget d).ker := Finite.of_injective i hi
  let : CharP K 3 := charP_of_injective_ringHom (inclusion (some ν : Place k)).injective 3
  exact le_antisymm ((Nat.card_le_card_of_injective i hi).trans bounds.2)
    (card_rationalTwo_le_kummer ν E (reduction_kernel_two (Valued.v : Valuation K Γ) E))

end
end Fpt.MilneTate
