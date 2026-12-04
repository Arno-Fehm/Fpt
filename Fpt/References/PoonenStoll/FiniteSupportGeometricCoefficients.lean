import Fpt.References.PoonenStoll.FiniteSupportGeometricUnit
import Fpt.References.PoonenStoll.FiniteSupportCoefficients

/-! A single finite exceptional set works for all embeddings of the
algebraic field of coefficients into the geometric local fields. -/
namespace Fpt.PoonenStoll
open Fpt.CompletedPlace Fpt.MilneTate.BrauerLocal ValuativeRel TauCeti
noncomputable section
variable {k D : Type} [Field k] [Finite k] [Field D] [Algebra (RatFunc k) D]
  [Algebra.IsAlgebraic (RatFunc k) D]

theorem geometric_coefficients_away (s : Finset Dˣ) :
    ∃ B : Finset (Place k), ∀ p ∉ B, ∀ j : D →+* SeparableClosure (FieldAt p),
      (∀ c, j (algebraMap (RatFunc k) D c) =
        algebraMap (FieldAt p) (SeparableClosure (FieldAt p)) (inclusion p c)) →
      ∀ a ∈ s, IsGeometricUnit p (j (a : D)) := by
  obtain ⟨B,hB⟩ := algebraic_units_away (k := k) s
  refine ⟨B, ?_⟩
  intro p hp j hj
  let K := FieldAt p
  let S := SeparableClosure K
  letI : ValuativeRel K := placeValuativeRel p
  let : IsNonarchimedeanLocalField K := placeIsLocalField p
  letI : ValuativeRel S := algebraicExtensionValuativeRel K S
  let : ValuativeExtension K S := algebraicExtension_valuativeExtension K S
  apply hB p hp ((valuation S).comap j)
  intro c hc
  change valuation S (j (algebraMap (RatFunc k) D c)) ≤ 1
  rw [hj c]
  apply (ValuativeRel.isEquiv ((valuation S).comap (algebraMap K S)) (valuation K)).le_one_iff_le_one.mpr
  let v : Valuation K Fpt.CompletedPlace.Γ := Valued.v
  let : v.Compatible := .ofValuation v
  exact (ValuativeRel.isEquiv v (valuation K)).le_one_iff_le_one.mp ((value_inclusion p c).le.trans hc)

end
end Fpt.PoonenStoll
