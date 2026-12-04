import Fpt.References.MilneConstant.ShaTowerPicard
import Fpt.References.MilneConstant.ShaGenericHOneLimit
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.CurveDualTateModule

/-! Characters of actual arithmetic Tate–Shafarevich towers, compared with
the integral dual of the geometric Jacobian through the cup–trace pairing. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open AlgebraicGeometry.Scheme.EtaleTorsor
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "Δ" => geometricConstantExtension k D S
local instance towerHOneAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance towerHOneClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local instance towerHOneTwoNeZero : NeZero (2:(κ)) := ⟨by
  have : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
  intro h
  have := (CharP.cast_eq_zero_iff (κ) 3 2).mp h
  omega⟩
local instance towerHOnePowerNeZero (n : ℕ) : NeZero ((2^n:ℕ):(κ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  infer_instance
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local notation "M" => geometricCurveModel k D
local notation "A" => GeometricPoints (constantModel D)

set_option maxHeartbeats 850000 in
/-- Every Tate-Sha class produces a homomorphism from all integral dual
coordinates of the elliptic torsion into the inverse limit of geometric étale
`H¹(C, ℤ/2ⁿ)`. Its finite values are exactly the original arithmetic characters. -/
theorem constantSha_hOneLimit (t : tateModule 2 (absoluteSha k (constantModel D))) :
    ∃ (z : tateModule 2 (cocycles (Galois D) A)) (H : dyadicDual A →+ sheafHOneLimit (M).C 2),
      (∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel D)).range (z.1 n) = (t.1 n).1) ∧
      ∀ u n, genericClassCharacter (M).C (2^n) ((H u).1 n) =
        modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n) (u.1 n) := by
  obtain ⟨z,rep,sol⟩ := constantSha_tower_etale_realization k D t
  obtain ⟨ζ, prim, _⟩ := exists_dyadic_primitive_roots (κ)
  let χ (n : ℕ) : dyadicDual A →+ (Galois (M).C.functionField → ZMod (2^n)) :=
    AddMonoidHom.mk' (fun u => modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n) (u.1 n))
      (fun _ _ => rfl)
  have extend (n : ℕ) (u : dyadicDual A) :
      ∃ T : EtaleTorsor (ULift.{1} (ZMod (2^n))) (M).C, T.galoisCharacter (𝟙 (M).C) = χ n u := by
    obtain ⟨T,eq⟩ := sol n (2^n) (ζ n) (prim n) (u.1 n)
    exact ⟨T,funext eq⟩
  have compat (n : ℕ) (u : dyadicDual A) (σ : Galois (M).C.functionField) :
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) _ (χ (n+1) u σ) = χ n u σ := by
    let g := (geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res σ
    let x := torsionValue (n+1) (z.1 (n+1)) (tateModule.pow_zsmul_coe z _) g
    have down : doubleTorsion n x = torsionValue n (z.1 n) (tateModule.pow_zsmul_coe z n) g :=
      Subtype.ext (tateModule.zsmul_coe_succ (evaluateTower z g) n)
    exact ((u.2 n x).symm.trans (congrArg (u.1 n) down))
  let : (M).C.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from (M).toBase]
    infer_instance⟩
  obtain ⟨H,h⟩ := exists_hOneLimit_of_generic_characters (M).C (M).toBase χ extend compat
  exact ⟨z,H,rep,h⟩

end
end Fpt.MilneConstant.ShaTate
