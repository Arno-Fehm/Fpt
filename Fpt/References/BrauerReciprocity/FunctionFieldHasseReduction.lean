import Fpt.References.BrauerReciprocity.CompletionNorm
import Fpt.References.BrauerReciprocity.ConstantPresentation
import Fpt.References.BrauerReciprocity.RestrictionAlgebra
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.AdjoinGenerator

/-! Brauer classes on a function field over a finite field are detected by the
actual place completions. A cyclic presentation and the function-field Hasse
norm theorem suffice. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.MilneTate.BrauerStage FunctionField TauCeti
open scoped AlgebraicCurve.Place
noncomputable section
set_option maxHeartbeats 1500000

private def canonicalRestriction {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Brauer.Group K) : Brauer.Group L :=
  Brauer.restrictionWith (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L) x

private theorem restriction_algebraMap {K L : Type} [Field K] [Field L] [A : Algebra K L]
    (x : Brauer.Group K) :
    Brauer.restriction (algebraMap K L) x = canonicalRestriction (L := L) x := by
  have h : (algebraMap K L).toAlgebra = A := Algebra.algebra_ext _ _ fun _ => rfl
  exact (restriction_composite (algebraMap K L) x).trans
    (congrArg (fun a => @canonicalRestriction K L _ _ a x) h)

variable (k K : Type) [Field k] [Finite k] [Field K]
  [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

/-- The arithmetic input for a cyclic stage of the separable closure. -/
abbrev CyclicStageHasseNorm (E : Stage K) [Algebra k E] [IsScalarTower k K E] : Prop :=
  ∀ a : Kˣ, (∀ w : AlgebraicCurve.Place k E, ∃ x : w.adicCompletion,
    Algebra.norm (w.restrict K).adicCompletion x = algebraMap K (w.restrict K).adicCompletion (a : K)) →
    ∃ x : E, Algebra.norm K x = (a : K)

private theorem split_cyclic_of_local (E : Stage K) [Algebra k E] [IsScalarTower k K E]
    [IsCyclic Gal(E/K)] (norms : CyclicStageHasseNorm k K E) (g : Gal(E/K)) (hg : ∀ s, s ∈ Subgroup.zpowers g) (a : Kˣ)
    (localZero : ∀ v : AlgebraicCurve.Place k K,
      Brauer.restriction (algebraMap K v.adicCompletion) (inflation E (cyclicClassAdd E g hg (.ofMul a))) = 0) :
    cyclicClassAdd E g hg (.ofMul a) = 0 := by
  have zero := (ClassFieldTower.Cohomology.finiteCyclicBaseUnitH2Class_eq_zero_iff_norm K E g hg a).mpr
  apply zero
  apply norms a
  let : AlgebraicCurve.HasPrincipalDivisors k K := (FunctionField.isCurveOver k K).toHasPrincipalDivisors
  let : AlgebraicCurve.HasPrincipalDivisors k E :=
    (_root_.ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K E).toHasPrincipalDivisors
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K E
  have gen : Algebra.adjoin K ({β} : Set E) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite K β).isAlgebraic, hβ]
    rfl
  intro w
  have : IsScalarTower K (w.restrict K).adicCompletion w.adicCompletion :=
    IsScalarTower.of_algebraMap_eq fun t => by
      rw [IsScalarTower.algebraMap_apply K E w.adicCompletion]
      exact AlgebraicCurve.Place.adicCompletionComap_algebraMap_algebraMap K w t
  let i := IsScalarTower.toAlgHom K E w.adicCompletion
  letI : Algebra K (SeparableClosure (w.restrict K).adicCompletion) :=
    closureAlgebra K (w.restrict K).adicCompletion
  let : IsScalarTower K (w.restrict K).adicCompletion (SeparableClosure (w.restrict K).adicCompletion) :=
    closureTower K (w.restrict K).adicCompletion
  let j : SeparableClosure K →ₐ[K] SeparableClosure (w.restrict K).adicCompletion := IsSepClosed.lift
  apply (cyclic_norm_on_base_change j E g hg i β
    (FunctionField.IdeleGroup.completion_adjoin_generator_eq_top w β gen) a).mp
  have eq := restriction_algebraMap (L := (w.restrict K).adicCompletion)
    (inflation E (cyclicClassAdd E g hg (.ofMul a)))
  exact eq.symm.trans (localZero (w.restrict K))

/-- Local-global injectivity for continuous H² of the scalar group over
any finite extension of k(T), including all places above infinity. -/
theorem brauer_zero_of_cyclic_hasse_norms
    (norms : ∀ (E : Stage K) [Algebra k E] [IsScalarTower k K E] [IsCyclic Gal(E/K)], CyclicStageHasseNorm k K E)
    (c : Brauer.Group K)
    (h : ∀ v : AlgebraicCurve.Place k K, Brauer.restriction (algebraMap K v.adicCompletion) c = 0) :
    c = 0 := by
  let : Algebra k (SeparableClosure K) := ((algebraMap K (SeparableClosure K)).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K (SeparableClosure K) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨n, a, rfl⟩ := exists_constant_cyclic_unit k K c
  let E := fullConstantDegreeStage k K (SeparableClosure K) (n : ℕ)
  let g := fullConstantDegreeFrobenius k K (SeparableClosure K) (n : ℕ)
  let : IsCyclic Gal(E/K) := isCyclic_fullConstantDegreeStage k K (SeparableClosure K) n
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq' rfl
  exact (congrArg (inflation E) (split_cyclic_of_local k K E (norms E) g (frobenius_generates k K n) a h)).trans
    (map_zero (inflation E))

end
end Fpt.BrauerReciprocity
