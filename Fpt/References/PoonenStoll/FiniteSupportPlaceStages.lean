import Fpt.References.PoonenStoll.FiniteSupportEmbeddedStage
import Fpt.References.PoonenStoll.FiniteSupportStageAt
import Mathlib.FieldTheory.PrimitiveElement

/-! At almost every place the image of a prescribed finite Galois stage of
the rational function field lies in a finite unramified layer of its
completion, for every choice of prolongation. -/
namespace Fpt.PoonenStoll
open Fpt.MilneTate.BrauerLocal Fpt.MilneTate.BrauerStage Fpt.BrauerReciprocity
open Fpt.CompletedPlace ValuativeRel TauCeti
noncomputable section
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] [Finite k]

theorem finite_stage_ramification (E : Stage (RatFunc k)) :
    {p : Place k | ¬ StageUnramifiedAt E p}.Finite := by
  classical
  obtain ⟨x,hx⟩ := Field.exists_primitive_element (RatFunc k) E
  obtain ⟨S,hS⟩ := separable_generator_unramified_away x (Algebra.IsSeparable.isSeparable (RatFunc k) x)
  apply S.finite_toSet.subset
  intro p hpbad
  change p ∈ S
  by_contra hp
  apply hpbad
  let K := FieldAt p
  let F := RatFunc k
  letI : ValuativeRel K := placeValuativeRel p
  let : IsNonarchimedeanLocalField K := placeIsLocalField p
  letI A : Algebra F K := (inclusion p).toAlgebra
  letI B : Algebra F (SeparableClosure K) := ((algebraMap K (SeparableClosure K)).comp (inclusion p)).toAlgebra
  let tower : @IsScalarTower F K (SeparableClosure K) A.toSMul
      (Algebra.toSMul : SMul K (SeparableClosure K)) B.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  intro j
  have val (c : F) (hc : p.val c ≤ 1) : valuation K (algebraMap F K c) ≤ 1 := by
    let v : Valuation K Fpt.CompletedPlace.Γ := Valued.v
    letI : v.Compatible := .ofValuation v
    apply (ValuativeRel.isEquiv v (valuation K)).le_one_iff_le_one.mp
    exact (value_inclusion p c).le.trans hc
  apply exists_unramified_layer_of_generator (K := K) E x hx _ j
  intro M _ _ _ _ _ _ _ _
  exact hS p hp K M val

end
end Fpt.PoonenStoll
