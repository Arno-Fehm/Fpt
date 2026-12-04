import Fpt.References.MilneTate.LocalHilbertStageColimit

/-! Comparison with a second realization of the Brauer group through the same
finite relative Brauer groups. The equivalence is normalized on every finite layer. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll
noncomputable section
variable {K : Type} [Field K] {B : Type*} [AddCommGroup B]

/-- A compatible family of injective finite-layer maps whose images cover `B`
identifies `B` with continuous field-unit cohomology. -/
def equivOfFiniteInflation (I : (E : Stage K) → finiteHTwo E →+ B)
    (hc : ∀ {E J : Stage K} (h : E ≤ J) (x : finiteHTwo E), I J ((transition h).onClasses x) = I E x)
    (hi : ∀ E, Function.Injective (I E)) (hs : ∀ b : B, ∃ E x, I E x = b) :
    Brauer.Group K ≃+ B := by
  let q := (existsUnique_extend I hc).exists.choose
  have hq (E : Stage K) (x : finiteHTwo E) : q (inflation E x) = I E x :=
    (existsUnique_extend I hc).exists.choose_spec E x
  apply AddEquiv.ofBijective q
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro a ha
    obtain ⟨E, x, rfl⟩ := exists_inflated_class a
    have hx : x = 0 := hi E ((hq E x).symm.trans (ha.trans (map_zero (I E)).symm))
    rw [hx, map_zero]
  · intro b
    obtain ⟨E, x, rfl⟩ := hs b
    exact ⟨inflation E x, hq E x⟩

theorem equivOfFiniteInflation_apply (I : (E : Stage K) → finiteHTwo E →+ B)
    (hc : ∀ {E J : Stage K} (h : E ≤ J) (x : finiteHTwo E), I J ((transition h).onClasses x) = I E x)
    (hi : ∀ E, Function.Injective (I E)) (hs : ∀ b : B, ∃ E x, I E x = b)
    (E : Stage K) (x : finiteHTwo E) :
    equivOfFiniteInflation I hc hi hs (inflation E x) = I E x :=
  (existsUnique_extend I hc).exists.choose_spec E x

end
end Fpt.MilneTate.BrauerStage
