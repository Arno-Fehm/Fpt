import Fpt.References.MilneTate.CupCharacters
import Fpt.References.MilneLocalEuler.ShapiroGalois

/-! Transporting scalar cup separation from a canonical absolute Galois group
to the isomorphic stabilizer of a point. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler.Shapiro Fpt.PoonenStoll.Connecting
noncomputable section
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {D : Type*} [AddCommGroup D]

private theorem restrict_cup_congr (e : H ≃ₜ* G) (a b : Character G) :
    restrictMuTwo (e : H →ₜ* G) (characterCup a b) =
      characterCup ((characterCongr e).symm a) ((characterCongr e).symm b) :=
  characterCup_restrict _ _ _

/-- Separation after any nonzero trace pulls back through a topological
group isomorphism. The trace and its witness may be given on the stabilizer. -/
theorem characterCup_separation_of_equiv (e : H ≃ₜ* G)
    (separates : ∀ τ : hTwo G MuTwo →+ D,
      (∃ ξ η : Character G, τ (characterCup ξ η) ≠ 0) →
      ∀ χ : Character G, (∀ ψ, τ (characterCup χ ψ) = 0) → χ = 0)
    (tr : hTwo H MuTwo →+ D) (hw : ∃ ξ η : Character H, tr (characterCup ξ η) ≠ 0)
    (χ : Character H) (hχ : ∀ ψ, tr (characterCup χ ψ) = 0) : χ = 0 := by
  let c := characterCongr e
  let τ := tr.comp (restrictMuTwo (e : H →ₜ* G))
  have val (u v : Character G) : τ (characterCup u v) =
      tr (characterCup (c.symm u) (c.symm v)) :=
    congrArg tr (restrict_cup_congr e u v)
  have hw' : ∃ ξ η : Character G, τ (characterCup ξ η) ≠ 0 := by
    obtain ⟨x,y,h⟩ := hw
    exact ⟨c x,c y,by simpa only [val, c.symm_apply_apply] using h⟩
  apply c.injective
  rw [map_zero]
  apply separates τ hw'
  intro v
  rw [val,c.symm_apply_apply]
  exact hχ _

end
end Fpt.MilneTate
