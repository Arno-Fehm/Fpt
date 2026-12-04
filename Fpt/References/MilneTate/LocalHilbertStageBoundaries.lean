import Fpt.References.MilneTate.LocalHilbertStageCohomology
import Fpt.References.MilneTate.LocalHilbertStagePrimitives

/-! Continuous nullhomotopies of inflated finite Brauer cocycles can be
witnessed by an ordinary finite-stage coboundary. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section
variable {K : Type} [Field K]

def finiteBoundary (J : Stage K) (f : Gal(J/K) → Coeff J) : finiteCocycles J :=
  ⟨groupCohomology.d₁₂ _ f,groupCohomology.d₁₂_apply_mem_cocycles₂ f⟩

theorem project_finiteBoundary (J : Stage K) (f : Gal(J/K) → Coeff J) :
    project J (finiteBoundary J f) = 0 :=
  (groupCohomology.H2π_eq_zero_iff _).mpr ⟨f,rfl⟩

theorem inflated_class_zero_iff_finite_boundary (E : Stage K) (z : finiteCocycles E) :
    inflation E (project E z) = 0 ↔
      ∃ (J : Stage K), E ≤ J ∧ ∃ f : Gal(J/K) → Coeff J,
        inflate J (finiteBoundary J f) = inflate E z := by
  constructor
  · intro h
    rw [inflation_project] at h
    obtain ⟨u,hu⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨J,hle,f,hf⟩ := exists_inflated_primitive E u
    refine ⟨J,hle,f,?_⟩
    rw [← hu]
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨g,j⟩
    change embed J ((Rep.ofAlgebraAutOnUnits K J).ρ (res J g) (f (res J j)) -
      f (res J g*res J j) + f (res J g)) = u g + g • u j - u (g*j)
    rw [map_add (embed J),map_sub (embed J),embed_action,← map_mul (res J),hf,hf,hf]
    abel
  · rintro ⟨J,_,f,h⟩
    rw [inflation_project,← h,← inflation_project,project_finiteBoundary,map_zero]

end
end Fpt.MilneTate.BrauerStage
