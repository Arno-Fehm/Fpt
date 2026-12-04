import Fpt.References.MilneConstant.ShaGeometricRealization
import Fpt.References.MilneConstant.ShaGeometricModelBase

/-! The smooth proper model of the actual geometric constant extension of an
arithmetic function field and the unramified elliptic monodromy on it. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicCurve
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S
local notation "κ" => separableClosure k S
local instance : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))

local notation "M" => geometricCurveModel k D

/-- Unramified geometric realization on the specific proper model, with the original
finite-field arithmetic cocycle as the only local input. -/
theorem constant_cocycle_etale_realization (n m : ℕ) [NeZero m] [NeZero (m : κ)]
    (ζ : rootsOfUnity m (κ)) (hζ : IsPrimitiveRoot (ζ:(κ)ˣ) m)
    (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m) :
    ∃ T : EtaleTorsor (ULift.{1} (ZMod m)) (M).C, ∀ σ : Galois (M).C.functionField,
      T.galoisCharacter (𝟙 (M).C) σ =
        φ (torsionValue n z tz ((geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res σ)) := by
  let : (M).C.Over (Spec (.of (κ))) := ⟨(M).toBase⟩
  have hcurve : IsCurve (M).toBase :=
    { krullDim_le_one := by exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (M).toBase 1 }
  let : IsCurve ((M).C ↘ Spec (.of (κ))) := hcurve
  let : SmoothOfRelativeDimension 1 ((M).C ↘ Spec (.of (κ))) := (inferInstance : SmoothOfRelativeDimension 1 (M).toBase)
  let : IsNoetherian (M).C := isNoetherian_of_locallyOfFiniteType (M).toBase
  exact exists_torsor_of_locally_soluble_cocycle (k:=k) («κ» := (κ)) (D:=D) (M).C (M).ffEquiv (algebraMap (κ) (Δ))
    (M).ffEquiv_algebraMap n m ζ hζ z tz localSol φ

end
end Fpt.MilneConstant.ShaTate
