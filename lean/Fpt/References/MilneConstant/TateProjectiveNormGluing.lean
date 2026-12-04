import Fpt.References.MilneConstant.TateNormCoordinateBound
import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum

/-! Regularity and gluing of field norms in projective chart coordinates. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ProjSpace

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Chartwise integral coefficients with the degree-one transition relation give
regular norm coefficients in the twist of degree equal to the field extension rank. -/
theorem exists_twistCompat_norm {k : Type u} [Field k] {Y : Scheme.{u}} {N : ℕ}
    (φ : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k))
    (U : Y.Opens) {K E : Type u} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [∀ i : Fin (N + 1), IsDomain Γ(Y, U ⊓ pullbackChart φ i)]
    [∀ i : Fin (N + 1), IsIntegrallyClosed Γ(Y, U ⊓ pullbackChart φ i)]
    [∀ i : Fin (N + 1), Algebra Γ(Y, U ⊓ pullbackChart φ i) K]
    [∀ i : Fin (N + 1), IsFractionRing Γ(Y, U ⊓ pullbackChart φ i) K]
    [∀ i : Fin (N + 1), Algebra Γ(Y, U ⊓ pullbackChart φ i) E]
    [∀ i : Fin (N + 1), IsScalarTower Γ(Y, U ⊓ pullbackChart φ i) K E]
    (mapOverlap : ∀ i j : Fin (N + 1), Γ(Y, (U ⊓ pullbackChart φ i) ⊓ pullbackChart φ j) →+* K)
    (hinj : ∀ i j, Function.Injective (mapOverlap i j))
    (hleft : ∀ i j (z : Γ(Y, U ⊓ pullbackChart φ i)),
      mapOverlap i j (restrictFun inf_le_left z) = algebraMap _ K z)
    (hright : ∀ i j (z : Γ(Y, U ⊓ pullbackChart φ j)),
      mapOverlap i j (restrictFun (le_inf (le_trans inf_le_left inf_le_left) inf_le_right) z) =
        algebraMap _ K z)
    (a : Fin (N + 1) → E)
    (ha : ∀ i, IsIntegral Γ(Y, U ⊓ pullbackChart φ i) (a i))
    (htrans : ∀ i j, a i = algebraMap K E
      (mapOverlap i j (restrictFun (le_trans inf_le_left inf_le_right) (frameUnit φ i j))) * a j) :
    ∃ n : ∀ i : Fin (N + 1), Γ(Y, U ⊓ pullbackChart φ i),
      TwistCompat φ (Module.finrank K E) U n ∧
        ∀ i, algebraMap _ K (n i) = Algebra.norm K (a i) := by
  choose n hn using fun i => exists_algebraMap_eq_norm_of_isIntegral (K := K) (ha i)
  refine ⟨n, ?_, hn⟩
  intro i j
  apply hinj i j
  rw [hleft, map_mul, map_pow, hright, hn i, hn j, htrans i j,
    map_mul, Algebra.norm_algebraMap]

end

end Fpt.MilneConstant

