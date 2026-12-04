import Fpt.References.MilneConstant.ThetaGroundOverlapLaws
import Fpt.References.MilneConstant.ThetaGeometricOverlapLawComparison

/-! Reflecting the equations of a geometric linearization to the ground
overlap once the two comparison morphisms have been identified. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor.DescentData' Scheme.Modules
open CategoryTheory.Pseudofunctor

universe u
noncomputable section
set_option quotPrecheck false

local notation "𝒞" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

variable {X Y X' Y' : Scheme.{u}}
  (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
  (square : a ≫ f = f' ≫ b)
  (s : ChosenPullback f f) (s' : ChosenPullback f' f')
  (t : ChosenPullback₃ s s s) (t' : ChosenPullback₃ s' s' s')
  (L : X.Modules) [L.IsInvertible]

local notation "L'" => (Scheme.Modules.pullback a).obj L

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unit and composition equations descend from the geometric
linearization when its overlap comparison is the normalized pullback
of the specified ground comparison. -/
theorem nonempty_overlapLinearization_of_geometric
    [IsAffineHom a] [Flat a] [Surjective a]
    (r : t'.pullback ⟶ t.pullback) [IsAffineHom r] [Flat r] [Surjective r]
    (r₁ : t'.p₁ ≫ a = r ≫ t.p₁) (r₂ : t'.p₂ ≫ a = r ≫ t.p₂)
    (r₃ : t'.p₃ ≫ a = r ≫ t.p₃) (r₀ : t'.p ≫ b = r ≫ t.p)
    (e : (Scheme.Modules.pullback s.p₁).obj L ≅ (Scheme.Modules.pullback s.p₂).obj L)
    (geom : OverlapLinearization f' s' t' L')
    (he : geom.iso.hom =
      relativeOverlapTransition 𝒞 f f' a b square s L e.hom s'.p s'.p₁ s'.p₂ s'.hp₁ s'.hp₂) :
    Nonempty (OverlapLinearization f s t L) := by
  obtain ⟨identity, compose⟩ :=
    normalized_laws_of_geometric 𝒞 f f' a b square s s' t t' L e.hom
      r r₁ r₂ r₃ r₀ geom.iso.hom he geom.identity geom.compose
  exact nonempty_overlapLinearization_of_normalized_laws f s t L e a r identity compose

end
end Fpt.MilneConstant.TateGraph
