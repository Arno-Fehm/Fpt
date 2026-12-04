import Fpt.References.MilneConstant.ShaGeometricModel
import Fpt.References.MilneConstant.ShaTateLift

/-! The finite-level geometric realization applies to each coordinate of the Tate
module of the actual arithmetic Tate–Shafarevich group. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "Δ" => geometricConstantExtension k D S
local instance : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local notation "M" => geometricCurveModel k D

/-- Every Tate-module element of the constant curve's arithmetic Sha has a single
tower of cocycles whose scalar characters all extend across the whole geometric
curve. The model and the restriction on Galois groups are fixed across the tower. -/
theorem constantSha_tower_etale_realization (t : tateModule 2 (absoluteSha k (constantModel D))) :
    ∃ z : tateModule 2 (cocycles (Galois D) (GeometricPoints (constantModel D))),
      (∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel D)).range (z.1 n) = (t.1 n).1) ∧
      ∀ (n m : ℕ) [NeZero m] [NeZero (m : κ)] (ζ : rootsOfUnity m (κ))
        (_ : IsPrimitiveRoot (ζ:(κ)ˣ) m) (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m),
        ∃ T : EtaleTorsor (ULift.{1} (ZMod m)) (M).C, ∀ σ : Galois (M).C.functionField,
          T.galoisCharacter (𝟙 (M).C) σ = φ (torsionValue n (z.1 n) (tateModule.pow_zsmul_coe z n)
            ((geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res σ)) := by
  obtain ⟨z,rep,sol⟩ := exists_constantSha_cocycleTower (k:=k) (E:=D) t
  exact ⟨z, rep, fun n m _ _ ζ hζ φ => constant_cocycle_etale_realization k D n m ζ hζ
    (z.1 n) (tateModule.pow_zsmul_coe z n) (fun w => sol w n) φ⟩

end
end Fpt.MilneConstant.ShaTate
