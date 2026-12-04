import Fpt.References.PoonenStoll.ChartReductionFamily
import Fpt.References.PoonenStoll.SmallResiduePlaces
import Fpt.References.PoonenStoll.FiniteSupportPlaceModel
import Fpt.References.PoonenStoll.AngularEvaluationTransport

/-! Integral polynomial models for the actual coefficient embedding into
each completion. Their residue degrees are bounded by a single global
bound, and only finitely many residue fields are smaller than that bound. -/
namespace Fpt.PoonenStoll
open Fpt.CompletedPlace GeometricModel EllipticFunction IsLocalRing Polynomial Filter
noncomputable section
variable {k ι : Type} [Field k] [Finite k] [Fintype ι]
local notation "F" => RatFunc k
local notation "D" => SeparableClosure (RatFunc k)

theorem eventually_large_residue (N : ℕ) :
    ∀ᶠ p : Place k in cofinite, N ≤ Nat.card (ResidueField (localValue p).valuationSubring) := by
  apply mem_cofinite.mpr
  apply (finite_small_residue_places N).subset
  intro p hp
  change ¬ N ≤ _ at hp
  change Nat.card (ResidueField (integers (FieldAt p))) < N
  rw [Fpt.BrauerReciprocity.place_residue_card, ← residue_card]
  exact lt_of_not_ge hp

theorem eventually_chart_models (P : ι → D[X]) :
    ∀ᶠ p : Place k in cofinite, ∃ Q : ι → (geometricValue p).valuationSubring[X], ∀ i,
      (Q i).map (geometricValue p).valuationSubring.subtype = (P i).map (chartEmbedding (inclusion p)) ∧
      ((Q i).map (residue (geometricValue p).valuationSubring) ≠ 0 ↔ P i ≠ 0) ∧
      ((Q i).map (residue (geometricValue p).valuationSubring)).natDegree = (P i).natDegree := by
  classical
  obtain ⟨S, hS⟩ := chart_family_models_away (k := k) P
  apply mem_cofinite.mpr
  apply S.finite_toSet.subset
  intro p hp
  by_contra outside
  apply hp
  apply hS p outside (chartEmbedding (inclusion p)) (geometricValue p)
  intro c hc
  have eq : chartEmbedding (inclusion p) (algebraMap F D c) = geometricInclusion p (inclusion p c) := by
    let K := FieldAt p
    letI : Algebra F K := (inclusion p).toAlgebra
    letI : Algebra F (SeparableClosure K) := ((geometricInclusion p).comp (inclusion p)).toAlgebra
    exact (IsSepClosed.lift : D →ₐ[F] SeparableClosure K).commutes c
  rw [eq]
  exact (compatible p).le_one_iff_le_one.mpr ((localValue_le_one p c).mpr hc)

end
end Fpt.PoonenStoll
