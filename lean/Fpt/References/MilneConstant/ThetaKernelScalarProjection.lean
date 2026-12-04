import Fpt.References.MilneConstant.GroundPolarizedQuotient
import Fpt.References.MilneConstant.ThetaDoubleScalarProjection
import Fpt.References.MilneConstant.ThetaGeometricKernelPair

/-! Scalar projection of the actual kernel overlap in translation coordinates. -/

namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "F" => Over.pullback β
local notation "π[" A "]" => pullback.fst (Over.hom A) β

set_option backward.isDefEq.respectTransparency false in
/-- The scalar-extension square on schemes underlying a morphism over `k`. -/
theorem isPullback_scalarProjection {A B : Over (Spec (.of k))} (q : A ⟶ B) :
    IsPullback π[A] ((F).map q).left q.left π[B] := by
  have h₁ : ((F).map q).left ≫ π[B] = π[A] ≫ q.left := by
    simp [Over.pullback_map_left]
  have h₂ : ((F).map q).left ≫ pullback.snd B.hom β = pullback.snd A.hom β :=
    ((F).map q).w
  have outer : IsPullback π[A] (((F).map q).left ≫ pullback.snd B.hom β)
      (q.left ≫ B.hom) β := by
    rw [h₂, Over.w q]
    exact IsPullback.of_hasPullback A.hom β
  exact outer.of_bot h₁.symm (IsPullback.of_hasPullback B.hom β)

variable {A B H : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable {q : A ⟶ B} (i : H ⟶ A)
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)

local notation "s" => kernelTranslationOverlap i ker
local notation "ker'" => isPullback_kernelPair_baseChange β i q ker
local notation "s'" => kernelTranslationOverlap ((F).map i) ker'

set_option backward.isDefEq.respectTransparency false in
/-- The scalar projection of the translated kernel pair has the prescribed
projection to each factor of the quotient's double overlap. -/
theorem exists_kernelScalarProjection :
    ∃ δ : (s').pullback ⟶ (s).pullback,
      (s').p₁ ≫ π[A] = δ ≫ (s).p₁ ∧ (s').p₂ ≫ π[A] = δ ≫ (s).p₂ ∧
      IsPullback δ ((s').p₁ ≫ ((F).obj A).hom) ((s).p₁ ≫ A.hom) β :=
  exists_doubleScalarProjection (s) (s') π[A] π[B] (isPullback_scalarProjection q)
    A.hom ((F).obj A).hom β (IsPullback.of_hasPullback A.hom β)

omit [GrpObj H] in
/-- The double overlap of a finite quotient of an abelian variety is compact
and separated over the ground field. -/
theorem kernelOverlap_compact_separated [IsAbelianVariety A] [IsFinite q.left] :
    CompactSpace (s).pullback ∧ IsSeparated ((s).p₁ ≫ A.hom) := by
  have : IsFinite (s).p₁ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) ker.flip (inferInstance : IsFinite q.left)
  have : IsProper A.hom := inferInstance
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (s).p₁, inferInstance⟩

end
end Fpt.MilneConstant.TateGraph
