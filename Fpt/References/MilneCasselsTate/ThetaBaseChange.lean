import Fpt.References.MilneCasselsTate.ThetaFunctions
import Fpt.Section03.General.EllipticLocalisation
import Fpt.References.PoonenStoll.BrauerScalars

/-! Compatibility of the scalar theta factors with the point extension
and the prolongation used in the arithmetic localization maps. -/

namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois
open Fpt.PoonenStoll
open scoped WeierstrassCurve.Affine
noncomputable section
set_option quotPrecheck false
attribute [local instance] Classical.decEq

section Tower
variable {K L S T : Type} [Field K] [Field L] [Field S] [Field T]
  [Algebra K L] [Algebra K S] [Algebra K T] [Algebra L T] [Algebra S T]
  [IsScalarTower K S T] [IsScalarTower K L T] (W : WeierstrassCurve K)

theorem factor_extendPoints (u : S) (P Q : Points W S) :
    algebraMap S T (factor u P Q) = factor (algebraMap S T u)
      (extendPoints W L S T P) (extendPoints W L S T Q) := by
  have zero : extendPoints W L S T 0=0 := map_zero _
  cases P with
  | zero =>
    change algebraMap S T 1 = factor _ (extendPoints W L S T 0) _
    rw [zero]; exact map_one _
  | some r y hr =>
    obtain ⟨hr',er⟩ := extendPoints_some W L S T hr
    rw [er]
    cases Q with
    | zero =>
      change algebraMap S T 1 = factor _ _ (extendPoints W L S T 0)
      rw [zero]; exact map_one _
    | some s z hs =>
      obtain ⟨hs',es⟩ := extendPoints_some W L S T hs
      rw [es]
      simp only [factor,(algebraMap S T).injective.eq_iff]
      split <;> first | exact map_neg _ _ | exact map_sub _ _ _

end Tower

section Field
variable {K L : Type} [Field K] [Field L] (W : WeierstrassCurve K) (ι : K →+* L)
local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L

/-- Scalar and elliptic restriction use the same coordinates on the
chosen separable closures. This formula applies to every place, including
infinity. -/
theorem local_factor (a : K) (P Q : Points W S) :
    letI := ι.toAlgebra
    letI : Algebra K T := ((algebraMap L T).comp ι).toAlgebra
    letI : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
    let j : S →ₐ[K] T := IsSepClosed.lift
    j (factor (algebraMap K S a) P Q) = factor (algebraMap L T (ι a))
      ((fieldLocalisation W ι).points P) ((fieldLocalisation W ι).points Q) := by
  letI := ι.toAlgebra
  letI : Algebra K T := ((algebraMap L T).comp ι).toAlgebra
  letI : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let j : S →ₐ[K] T := IsSepClosed.lift
  letI := j.toAlgebra
  have he : algebraMap S T (algebraMap K S a) = algebraMap L T (ι a) := j.commutes a
  exact (factor_extendPoints (L:=L) («T» := T) W (algebraMap K S a) P Q).trans
    (congrArg (fun u : T => factor u (extendPoints W L S T P) (extendPoints W L S T Q)) he)
end Field
end
end Fpt.MilneCasselsTate.Theta
