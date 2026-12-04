import Fpt.References.BrauerReciprocity.ScalarHThreeTsen
import Fpt.References.BrauerReciprocity.GeometricVanishing
import Fpt.References.MilneTate.BrauerLocal.TauComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousMulEquiv
import TauCeti.FieldTheory.GaloisCohomology.Kummer

/-! # The geometric subgroup of the arithmetic Galois group

Transport geometric Tsen vanishing to the actual fixing subgroup, retaining the
arithmetic separable closure and its given action on scalar coefficients. -/

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open Fpt.PoonenStoll Fpt.MilneTate.BrauerLocal FunctionField

namespace Fpt.BrauerReciprocity

noncomputable section

variable {K : Type} [Field K]

/-- In degree two the action on the ambient separable closure gives the
Brauer group of the intermediate field. -/
theorem subgroup_scalarH2 (E : IntermediateField K (SeparableClosure K))
    (zero : Subsingleton (Brauer.Group E)) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ E.val.fieldRange.fixingSubgroup
      (Brauer.Scalars K))) := by
  let Z := E.val.fieldRange.fixingSubgroup
  have : CompactSpace Z := isCompact_iff_compactSpace.mp
    (InfiniteGalois.fixingSubgroup_isClosed E.val.fieldRange).isCompact
  let modEquiv : Brauer.Scalars K ≃+ UnitsCoeff E :=
    { unitsCoeffMap K E E.val with
      invFun := unitsCoeffMapSymm K E E.val
      left_inv := unitsCoeffMapSymm_unitsCoeffMap K E E.val
      right_inv := unitsCoeffMap_unitsCoeffMapSymm K E E.val }
  let e := absoluteGaloisGroupEquivFixingSubgroup K E E.val
  have : WeaklyLocallyCompactSpace Z := ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  have : T2Space Z := inferInstanceAs (T2Space (↥E.val.fieldRange.fixingSubgroup))
  have : LocallyCompactSpace Z := WeaklyLocallyCompactSpace.locallyCompactSpace
  let comparison := explicitMap2Equiv Z (Brauer.Scalars K) (AbsoluteGaloisGroup E) (UnitsCoeff E)
    e modEquiv continuous_of_discreteTopology continuous_of_discreteTopology
      (fun g x ↦ unitsCoeffMap_smul K E E.val g x)
  let B := (((explicitH2AddEquivContinuousCohomology Z (Brauer.Scalars K)).symm.trans comparison).trans
    (unitsRepH2Equiv E)).trans (tauBrauerEquiv E).symm
  exact B.injective.subsingleton

/-- Higher geometric vanishing also holds on the actual closed subgroup of the
ambient absolute Galois group. -/
theorem subgroup_hThree_over_closed_constants (E : IntermediateField K (SeparableClosure K))
    (C : Type) [Field C] [IsAlgClosed C] [Algebra C E]
    (x : E) (hx : Transcendental C x)
    (hfin : FiniteDimensional (IntermediateField.adjoin C ({x} : Set E)) E)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction E.val.fieldRange.fixingSubgroup M] [ContinuousSMul E.val.fieldRange.fixingSubgroup M] :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ E.val.fieldRange.fixingSubgroup M)) := by
  let Z := E.val.fieldRange.fixingSubgroup
  let Γ := Field.absoluteGaloisGroup E
  let e : Γ ≃ₜ* Z := (ValuationTheory.Completion.separableClosureAutContinuousEquiv E).trans
    (absoluteGaloisGroupEquivFixingSubgroup K E E.val)
  letI : DistribMulAction Γ M := DistribMulAction.compHom M e.toMonoidHom
  have : ContinuousSMul Γ M :=
    ⟨(continuous_smul : Continuous (fun p : Z × M ↦ p.1 • p.2)).comp
      (e.continuous.prodMap continuous_id)⟩
  let iso := e.continuousCohomologyIso (ofDiscreteModule ℤ Z M) 3
  have h : Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ Γ M)) :=
    geometric_subsingleton_cohomology C x hx hfin M 0
  have hres : Subsingleton (continuousCohomology 3 (TopRep.res e.toMonoidHom (ofDiscreteModule ℤ Z M))) :=
    h
  exact ⟨fun a b ↦ iso.toContinuousLinearEquiv.injective (hres.allEq _ _)⟩

variable (k : Type) [Field k] [Finite k] (K : Type) [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [Algebra k (SeparableClosure K)] [IsScalarTower k K (SeparableClosure K)]

/-- The two geometric groups required by procyclic descent vanish for
the actual separable-function-field scalar module. -/
theorem scalar_geometric_vanishing :
    let F := geometricConstantExtension k K (SeparableClosure K)
    let Z := F.fixingSubgroup
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ Z (Brauer.Scalars K))) ∧
      Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ Z (Brauer.Scalars K))) := by
  let F := geometricConstantExtension k K (SeparableClosure K)
  let C := separableClosure k (SeparableClosure K)
  letI : Algebra C F := constantAlgebra (K := K) C
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (R := k) (K := C)
  have : AlgebraicCurve.IsCurveOver k K := FunctionField.isCurveOver k K
  have : Algebra.EssFiniteType k K := FunctionField.essFiniteType k K
  have : IsScalarTower k C F := constantScalarTower (K := K) C
  obtain ⟨x, hx, hfin, _⟩ := AlgebraicCurve.exists_separatingParameter_constantBaseChange
    (k := k) (constantExtension_adjoin_originalField (K := K) C)
  have h0 : Subsingleton (Brauer.Group F) :=
    ⟨fun v w ↦ (geometric_brauer_eq_zero k K (SeparableClosure K) v).trans
      (geometric_brauer_eq_zero k K (SeparableClosure K) w).symm⟩
  let P (F' : IntermediateField K (SeparableClosure K)) := Subsingleton
      (continuousCohomology 2 (ofDiscreteModule ℤ F'.fixingSubgroup (Brauer.Scalars K))) ∧
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ F'.fixingSubgroup (Brauer.Scalars K)))
  change P F
  rw [← show P F.val.fieldRange = P F from congrArg P F.fieldRange_val]
  have h1 := subgroup_scalarH2 F h0
  have h2 := subgroup_hThree_over_closed_constants F C x hx hfin (Brauer.Scalars K)
  exact ⟨h1, h2⟩

end
end Fpt.BrauerReciprocity
