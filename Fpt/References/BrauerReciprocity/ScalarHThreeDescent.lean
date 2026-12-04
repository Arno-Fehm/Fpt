import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-! # Descent of degree-three vanishing

For a closed subgroup (N) let (I) be the relative coinduced module. A
resolution (0 → M → I → I → V → 0) with rational cokernel descends
degree-three vanishing from (N) to (G) when the second cohomology on
(N) also vanishes. -/

open CategoryTheory TauCeti TauCeti.ContCohomology

namespace Fpt.BrauerReciprocity

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (N : Subgroup G) (closed : IsClosed (N : Set G))
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

include closed

/-- The two exact sequences associated to a difference endomorphism of the
coinduced module descend the geometric vanishing to degree three. -/
theorem subsingleton_hThree_of_coinduced_resolution
    (V : Type u) [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [DistribMulAction G V] [ContinuousSMul G V] [Module ℚ V]
    (S : DiscreteShortExact G (CoindQuotient G N M) (DiscreteCoind G N M) V)
    [Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ N M))]
    [Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ N M))] :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ G M)) := by
  have coind (i : ℕ) [Subsingleton (continuousCohomology i (ofDiscreteModule ℤ N M))] :
      Subsingleton (continuousCohomology i (ofDiscreteModule ℤ G (DiscreteCoind G N M))) :=
    (TauCeti.ContinuousCohomology.bijective_shapiroMap N closed M i).1.subsingleton
  have := coind 2
  have := coind 3
  letI : Module ℚ (ofDiscreteModule ℤ G V).V := inferInstanceAs (Module ℚ V)
  have : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ G V)) :=
    TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_module_rat 0
  have : Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ G (CoindQuotient G N M))) :=
    (S.coeffMap_incl_injective (n := 1)).subsingleton
  exact ((coindShortExact G N M).coeffMap_incl_injective (n := 2)).subsingleton

end Fpt.BrauerReciprocity
