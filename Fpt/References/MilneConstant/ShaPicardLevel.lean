import Fpt.References.MilneConstant.ShaPicardCoordinates
import Fpt.References.MilneConstant.ShaGeometricModel

/-! Picard coordinates on the proper geometric model of the arithmetic field. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "Δ" => geometricConstantExtension k D S
local instance picardLevelAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance picardLevelClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local notation "M" => geometricCurveModel k D

/-- Structural map of the geometric model. -/
abbrev geometricModelOver : (M).C.Over (Spec (.of (κ))) := ⟨(M).toBase⟩
attribute [local instance] geometricModelOver

omit [CharP k 3] in
theorem geometricModelIsCurve : IsCurve ((M).C ↘ Spec (.of (κ))) := by
  change IsCurve (M).toBase
  exact { krullDim_le_one := by exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (M).toBase 1 }
omit [CharP k 3] in
theorem geometricModelSmooth : SmoothOfRelativeDimension 1 ((M).C ↘ Spec (.of (κ))) :=
  (inferInstance : SmoothOfRelativeDimension 1 (M).toBase)
omit [CharP k 3] in
theorem geometricModelProper : IsProper ((M).C ↘ Spec (.of (κ))) :=
  (inferInstance : IsProper (M).toBase)
omit [CharP k 3] in
theorem geometricModelNoetherian : IsNoetherian (M).C :=
  isNoetherian_of_locallyOfFiniteType (M).toBase
attribute [local instance] geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian

local notation "F" => Scheme.functionField (AlgebraicCurve.CurveModel.C (geometricCurveModel k D))
local notation "Ω" => SeparableClosure F

/-- The embedding used for the roots of unity of every Kummer equation. -/
def geometricConstantMap : (κ) →+* Ω :=
  (algebraMap F Ω).comp (((M).C ↘ Spec (.of (κ))).functionFieldConstants)

/-- Scalar character of the given arithmetic cocycle on the proper geometric model. -/
def modelScalar (n m : ℕ) (z : cocycles (Galois D) (GeometricPoints (constantModel D)))
    (tz : (2:ℤ)^n • z = 0)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (σ : Galois F) : ZMod m :=
  φ (torsionValue n z tz ((geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res σ))

set_option maxHeartbeats 650000 in
/-- The full family of scalar coordinates of each locally soluble cocycle is
represented by an additive map into the torsion of the actual geometric Picard group. -/
theorem modelPicardCoordinates (n m : ℕ) [NeZero m] [NeZero (m : κ)]
    (ζ : rootsOfUnity m (κ)) (hζ : IsPrimitiveRoot (ζ:(κ)ˣ) m)
    (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range) :
    Nonempty (PicardCoordinates («κ» := (κ)) (M).C m (geometricConstantMap k D ((ζ:(κ)ˣ):κ))
      (modelScalar k D n m z tz)) := by
  obtain ⟨H,h⟩ := exists_geometricPicardHom (k:=k) («κ» := (κ)) (D:=D) (M).C
    (M).ffEquiv (algebraMap (κ) (Δ)) (M).ffEquiv_algebraMap n m ζ hζ z tz localSol
  refine ⟨H, fun φ => ?_⟩
  obtain ⟨b,u,div,hu,root,action⟩ :=
    exists_geometric_representative_of_locally_soluble_cocycle (k:=k) («κ» := (κ)) (D:=D)
      (M).C (M).ffEquiv (algebraMap (κ) (Δ)) (M).ffEquiv_algebraMap n m ζ hζ z tz localSol φ
  let f : KummerFunction (M).C.div (geometricConstantMap k D ((ζ:(κ)ˣ):κ))
      (modelScalar k D n m z tz φ) :=
    ⟨⟨Additive.ofMul b, div⟩, Units.mk0 u hu, Units.ext root, action⟩
  exact ⟨f, h φ f⟩

end
end Fpt.MilneConstant.ShaTate
