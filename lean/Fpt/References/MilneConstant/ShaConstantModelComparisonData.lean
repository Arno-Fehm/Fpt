import Fpt.References.MilneConstant.ShaConstantModelComparisonFields
import Fpt.References.MilneConstant.ShaConstantModelComparisonGeneric
import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase

/-! A descent presentation keeps the projections to the arithmetic curve and
to the constant field, together with the actual inclusion of arithmetic germs.
The presentation is indexed by the constant subfield inside the ambient field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open FunctionField AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
noncomputable section
set_option quotPrecheck false

section Presentation
variable {c D S : Type} [Field c] [Field D] [Field S] [Algebra c D] [Algebra D S]
  [Algebra c S] [IsScalarTower c D S] (M₀ : CurveModel c D) (I : IntermediateField c S)
local notation "Δ" => IntermediateField.adjoin D (I : Set S)
local instance : Algebra I (Δ) := constantAlgebra (K:=D) I

structure ConstantModelDescent where
  model : CurveModel I (Δ)
  geometric : GeometricallyIntegral model.toBase
  baseChange : model.C ≅ pullback M₀.toBase (specMap c I)
  overConstants : baseChange.hom ≫ pullback.snd M₀.toBase (specMap c I) = model.toBase
  arithmeticGerm (U : M₀.C.Opens) [Nonempty U]
      [Nonempty ((baseChange.hom ≫ pullback.fst M₀.toBase (specMap c I)) ⁻¹ᵁ U)]
      (f : Γ(M₀.C,U)) :
    model.ffEquiv.symm (model.C.germToFunctionField
      ((baseChange.hom ≫ pullback.fst M₀.toBase (specMap c I)) ⁻¹ᵁ U)
      (((baseChange.hom ≫ pullback.fst M₀.toBase (specMap c I)).app U).hom f)) =
    algebraMap D (Δ) (genericFieldSourceRingEquiv (arithmeticGenericSource M₀) (M₀.C.germToFunctionField U f))

variable {M₀ I} (d : ConstantModelDescent M₀ I)

def ConstantModelDescent.projection : d.model.C ⟶ M₀.C :=
  d.baseChange.hom ≫ pullback.fst M₀.toBase (specMap c I)

theorem ConstantModelDescent.isPullback :
    IsPullback d.projection d.model.toBase M₀.toBase (specMap c I) := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ d.baseChange rfl d.overConstants
  rw [ConstantModelDescent.projection,Category.assoc,pullback.condition,← Category.assoc,d.overConstants]

end Presentation

variable (k D : Type) [Field k] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "c₀" => algebraicClosure k D

local instance : IsScalarTower k (c₀) S := IsScalarTower.to₁₂₄ k (c₀) D S

/-- This subfield has the same elements as the original constant field and
the larger arithmetic scalar structure required by the descent square. -/
def geometricConstantsOverFull : IntermediateField (c₀) S :=
  (separableClosure k S).toSubfield.toIntermediateField (fun x => by
    change IsSeparable k (algebraMap D S (x:D))
    exact IsSeparable.map (IsScalarTower.toAlgHom k (c₀) S)
      (IsScalarTower.toAlgHom k (c₀) S).injective (Algebra.IsSeparable.isSeparable k x))

theorem geometricConstantsOverFull_eq :
    geometricConstantsOverFull k D = separableClosure (c₀) S := by
  ext t
  exact Set.ext_iff.mp (geometricConstants_carrier_eq k (c₀) S) t

/-- The literal full-constant-field inclusion into the geometric constants
appearing in the existing Sha construction. -/
abbrev fullConstantsAlgebra : Algebra (c₀) (separableClosure k S) :=
  inferInstanceAs (Algebra (c₀) (geometricConstantsOverFull k D))

end
end Fpt.MilneConstant.ShaTate
