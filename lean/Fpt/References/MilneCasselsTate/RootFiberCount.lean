import Fpt.References.MilneCasselsTate.RootPlaceOrbits

/-! Bound the number of decomposition-group orbits by the total number
of places in all the fields of definition of the global orbits. -/
namespace Fpt.MilneCasselsTate
open Fpt.CompletedPlace MulAction
open scoped AlgebraicCurve.Place
noncomputable section
attribute [local instance] Classical.decEq

variable {k K X : Type} [Field k] [Field K] [Algebra k K]
    [AlgebraicCurve.HasPrincipalDivisors k K] [Finite X]
    [MulAction Gal(SeparableClosure K/K) X]
local notation "G" => Gal(SeparableClosure K/K)
local notation "Ω" => orbitRel.Quotient G X
abbrev orbitField (o : Ω) := IntermediateField.fixedField (stabilizer G o.out)

theorem local_orbits_card_le_root_fibers
    (ho : ∀ o : Ω, IsOpen (stabilizer G o.out : Set G))
    [∀ o : Ω, Algebra k (orbitField o)] [∀ o : Ω, IsScalarTower k K (orbitField o)]
    [∀ o : Ω, FiniteDimensional K (orbitField o)] [∀ o : Ω, AlgebraicCurve.HasPrincipalDivisors k (orbitField o)]
    (v : AlgebraicCurve.Place k K) {Y : Type} [Finite Y]
    [MulAction Gal(SeparableClosure v.adicCompletion/v.adicCompletion) Y] (e : X ≃ Y)
    (compat : ∀ (s : Gal(SeparableClosure v.adicCompletion/v.adicCompletion)) (x : X),
      e (fieldRestriction (algebraMap K v.adicCompletion) s • x) = s • e x) :
    Nat.card (orbitRel.Quotient Gal(SeparableClosure v.adicCompletion/v.adicCompletion) Y) ≤
      Nat.card ((o : Ω) × v.fiber (orbitField o)) := by
  let Δ := orbitRel.Quotient Gal(SeparableClosure v.adicCompletion/v.adicCompletion) Y
  let above (t : Δ) : Ω := ⟦e.symm t.out⟧
  letI : Fintype Ω := Fintype.ofFinite _
  have size (o : Ω) : Nat.card {t : Δ // above t = o} ≤ Nat.card (v.fiber (orbitField o)) := by
    have reaches (t : {t : Δ // above t = o}) : ∃ g : G, g • o.out = e.symm t.val.out := by
      apply orbitRel_apply.mp
      exact Quotient.exact (t.property.trans o.out_eq'.symm)
    choose g hg using reaches
    apply local_orbits_card_le_places o.out (ho o) v g
    intro t u s hs
    rw [hg, hg] at hs
    have action := congrArg e hs
    rw [compat, e.apply_symm_apply, e.apply_symm_apply] at action
    apply Subtype.ext
    have same : (⟦t.val.out⟧ : Δ) = ⟦u.val.out⟧ :=
      Quotient.sound ⟨s⁻¹, inv_smul_eq_iff.mpr action.symm⟩
    exact t.val.out_eq'.symm.trans (same.trans u.val.out_eq')
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv above)]
  rw [Nat.card_sigma, Nat.card_sigma]
  exact Finset.sum_le_sum (fun o _ => size o)

end
end Fpt.MilneCasselsTate
