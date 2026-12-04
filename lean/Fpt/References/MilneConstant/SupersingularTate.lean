import Fpt.References.MilneConstant.SupersingularTwoTorsion
import Fpt.References.MilneConstant.TateModuloTwo
import Fpt.References.MilneGoodReduction.GeometricHalving
import Fpt.References.MilneLocalEuler.TwoTorsion
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Endomorphisms of the integral two-adic Tate module of `y²=x³-x`. -/
namespace Fpt.MilneConstant.Supersingular
open Fpt.CharThree AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3] [IsSepClosed K]
private local instance : (constantModel K).IsElliptic := shortModel_elliptic one_ne_zero
private local instance : NeZero (2:K) := ⟨fun h => by have := (CharP.cast_eq_zero_iff K 3 2).mp h; omega⟩

theorem constant_divisible (x : E K) : ∃ y : E K, (2:ℤ) • y = x :=
  Fpt.MilneGoodReduction.doubling_surjective (constantModel K) x

theorem rank_two : Nonempty (tateModule 2 (E K) ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2])) := by
  apply tateModule.nonempty_linearEquiv_of_natCard_eq 2 (E K) constant_divisible 2
  let e : AddSubgroup.torsionBy (E K) (2:ℤ) ≃ Fpt.Kummer.torsionTwo (E K) :=
    Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  exact (Nat.card_congr e).trans (Fpt.MilneLocalEuler.card_twoTorsion (constantModel K).toAffine)

/-- Every integral two-adic endomorphism is in the span of the endomorphisms
obtained by adding and composing the two displayed Weierstrass automorphisms. -/
theorem tate_endomorphism_span (i : Kˣ) (hi : (i : K)^2 = -1) :
    Submodule.span ℤ_[2] (tateModule.map (ℓ:=2) ''
      (coordinateRingOfEndomorphisms i hi : Set (AddMonoid.End (E K)))) = ⊤ := by
  obtain ⟨e⟩ := rank_two (K:=K)
  let : Module.Free ℤ_[2] (tateModule 2 (E K)) := Module.Free.of_equiv e.symm
  let : Module.Finite ℤ_[2] (tateModule 2 (E K)) := Module.Finite.equiv e.symm
  apply tate_span_of_realizes_two constant_divisible constant_divisible (coordinateRingOfEndomorphisms i hi).toAddSubgroup
  change ∀ f : AddSubgroup.torsionBy (E K) ((2:ℤ)^1) →+ E K,
    ∃ g ∈ coordinateRingOfEndomorphisms i hi, ∀ x : AddSubgroup.torsionBy (E K) ((2:ℤ)^1), g x.1 = f x
  have at_level (m : ℤ) (hm : m=2) : ∀ f : AddSubgroup.torsionBy (E K) m →+ E K,
      ∃ g ∈ coordinateRingOfEndomorphisms i hi, ∀ x : AddSubgroup.torsionBy (E K) m, g x.1 = f x := by
    subst m; exact endomorphism_on_two i hi
  exact at_level _ (pow_one _)

end
end Fpt.MilneConstant.Supersingular
