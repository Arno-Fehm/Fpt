import Fpt.Section03.General.AbsoluteInertia
import Fpt.Section03.General.Localisation
import Fpt.Section03.CharThree.WildCubic

/-! The absolute restriction map induced by the completion embedding,
using the same choice of a separable-closure embedding as elliptic
localization. -/
namespace Fpt.CompletedPlace
noncomputable section
variable {k : Type} [Field k]

def fieldRestriction {K F : Type} [Field K] [Field F] (i : K →+* F) :
    (SeparableClosure F ≃ₐ[F] SeparableClosure F) →ₜ* (SeparableClosure K ≃ₐ[K] SeparableClosure K) := by
  letI := i.toAlgebra
  letI : Algebra K (SeparableClosure F) := ((algebraMap F (SeparableClosure F)).comp i).toAlgebra
  have : IsScalarTower K F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq' rfl
  let j : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  letI := j.toAlgebra
  exact Kummer.restrictGalois K F (SeparableClosure K) (SeparableClosure F)

/-- The chosen restriction map is characterized by equivariance with
respect to its embedding of separable closures. -/
theorem fieldRestriction_embedding {K F : Type} [Field K] [Field F] (i : K →+* F) :
    letI : Algebra K F := i.toAlgebra
    letI : Algebra K (SeparableClosure F) :=
      ((algebraMap F (SeparableClosure F)).comp i).toAlgebra
    ∃ j : SeparableClosure K →ₐ[K] SeparableClosure F,
      ∀ (g : Gal(SeparableClosure F/F)) (x : SeparableClosure K),
        j (fieldRestriction i g x) = g (j x) := by
  letI : Algebra K F := i.toAlgebra
  letI : Algebra K (SeparableClosure F) := ((algebraMap F (SeparableClosure F)).comp i).toAlgebra
  let : IsScalarTower K F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq' rfl
  let j : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  letI := j.toAlgebra
  refine ⟨j, fun g x => ?_⟩
  exact Kummer.restrictGalois_apply K F (SeparableClosure K) (SeparableClosure F) g x

def placeRestriction (ν : FinitePlace k) := fieldRestriction (inclusion (some ν : Place k))

end
end Fpt.CompletedPlace
