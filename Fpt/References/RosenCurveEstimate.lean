import Fpt.References.RosenBoundary
import Fpt.References.RosenWeilEstimate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A uniform lower bound on the points of a fixed open curve follows
from Hasse–Weil on a proper curve with finite complement. -/

namespace Fpt.Rosen

open AlgebraicGeometry CategoryTheory

universe u

/-- For a fixed compactification, the Hasse–Weil estimate on the proper
curve yields the integral lower bound for rational points of its open part. -/
theorem rationalPoint_lower_of_hasse_weil {k : Type u} [Field k] [Finite k]
    {U X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (i : U ⟶ X) [IsOpenImmersion i]
    (hs : (Set.range i.base)ᶜ.Finite) (betti : ℕ)
    (hasse : ∀ (E : Type u) [Field E] [Finite E] [Algebra k E],
      let n := Module.finrank k E
      |(Nat.card (RationalPoint p E) : ℝ) - ((Nat.card k : ℝ)^n + 1)| ≤
        (betti : ℝ) * (Nat.card k : ℝ)^((n : ℝ)/2)) :
    ∃ B : ℕ, ∀ (E : Type u) [Field E] [Finite E] [Algebra k E],
      let n := Module.finrank k E
      Nat.card k^n + 1 ≤ Nat.card (RationalPoint (i ≫ p) E) + betti*Nat.card k^(n/2+1) + B := by
  obtain ⟨B, boundary⟩ := card_rationalPoint_le_add_boundary p i hs (AlgebraicClosure k)
  refine ⟨B, fun E _ _ _ => ?_⟩
  let : Module.Finite k E := Module.Finite.of_finite
  let j : E →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  exact affine_lower_of_hasse_weil Finite.one_lt_card.le (hasse E) (boundary E j.toRingHom)

end Fpt.Rosen
