import Fpt.References.MilneConstant.ShaPicardLevel
import Fpt.References.MilneConstant.DyadicRoots
import Fpt.References.MilneConstant.ShaTowerTorsors

/-! Integral Picard-valued monodromy of the constant elliptic curve over a
characteristic-three arithmetic function field. -/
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
local instance towerPicardAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance towerPicardClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local instance towerPicardTwoNeZero : NeZero (2:(κ)) := ⟨by
  have : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
  intro h
  have := (CharP.cast_eq_zero_iff (κ) 3 2).mp h
  omega⟩
local instance towerPicardPowerNeZero (n : ℕ) : NeZero ((2^n:ℕ):(κ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  infer_instance
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local notation "M" => geometricCurveModel k D
local notation "A" => GeometricPoints (constantModel D)

set_option maxHeartbeats 750000 in
omit [CharP D 3] in
/-- Compatibility for specified representatives of every finite Picard coordinate. -/
theorem modelPicardCoordinates_transition (z : tateModule 2 (cocycles (Galois D) A))
    (ζ : (n : ℕ) → rootsOfUnity (2^n) (κ))
    (prim : ∀ n, IsPrimitiveRoot (ζ n:(κ)ˣ) (2^n)) (square : ∀ n, (ζ (n+1):(κ)ˣ)^2 = (ζ n:(κ)ˣ))
    (H : (n : ℕ) → PicardCoordinates («κ» := (κ)) (M).C (2^n)
      (geometricConstantMap k D ((ζ n:(κ)ˣ):κ))
      (modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n)))
    (n : ℕ) (high low) (h : CompatibleDualCoordinates («A» := A) n high low) :
    (2:ℕ) • ((H (n+1)).hom high).1 = ((H n).hom low).1 := by
  let : NeZero ((2^n*2:ℕ):(κ)) := ⟨by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne (2:(κ)))⟩
  let c := geometricConstantMap k D
  have root : (c ((ζ (n+1) : (κ)ˣ):κ))^2 = c ((ζ n : (κ)ˣ):κ) :=
    (c.map_pow _ _).symm.trans (congrArg c (congrArg (fun u : (κ)ˣ => (u:κ)) (square n)))
  apply PicardCoordinates.transition («κ» := (κ)) (M).C root
    ((IsPrimitiveRoot.coe_units_iff.mpr (prim n)).map_of_injective c.injective)
    (H (n+1)) (H n) high low
  intro σ
  let g := (geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res σ
  let x := torsionValue (n+1) (z.1 (n+1)) (tateModule.pow_zsmul_coe z _) g
  have down : doubleTorsion n x = torsionValue n (z.1 n) (tateModule.pow_zsmul_coe z n) g :=
    Subtype.ext (tateModule.zsmul_coe_succ (evaluateTower z g) n)
  exact (congrArg low down.symm).trans ((h x).trans (ZMod.cast_eq_val _))

set_option maxHeartbeats 900000 in
/-- Every Tate-Sha element admits a tower of arithmetic cocycles whose coordinate
homomorphisms into the actual geometric Picard groups commute with reduction.
The induced homomorphism to the integral Tate module has exactly these finite values. -/
theorem constantSha_tower_picard_realization (t : tateModule 2 (absoluteSha k (constantModel D))) :
    ∃ (z : tateModule 2 (cocycles (Galois D) A))
      (ζ : (n : ℕ) → rootsOfUnity (2^n) (κ))
      (H : (n : ℕ) → PicardCoordinates («κ» := (κ)) (M).C (2^n)
        (geometricConstantMap k D ((ζ n : (κ)ˣ):κ))
        (modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n)))
      (P : dyadicDual A →+ tateModule 2 (Additive (M).C.Pic)),
      (∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel D)).range (z.1 n) = (t.1 n).1) ∧
      (∀ w : AlgebraicCurve.Place k D, ∀ n,
        (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles (z.1 n) ∈
          (geometricCoboundary ((constantModel D).map (completionInclusion w))).range) ∧
      (∀ n, IsPrimitiveRoot (ζ n : (κ)ˣ) (2^n)) ∧
      (∀ n, (ζ (n+1) : (κ)ˣ)^2 = (ζ n : (κ)ˣ)) ∧
      (∀ n high low, CompatibleDualCoordinates n high low →
        (2:ℕ) • ((H (n+1)).hom high).1 = ((H n).hom low).1) ∧
      ∀ φ n, (P φ).1 n = ((H n).hom (φ.1 n)).1 := by
  obtain ⟨z,rep,sol⟩ := exists_constantSha_cocycleTower (k:=k) (E:=D) t
  obtain ⟨ζ, prim, square⟩ := exists_dyadic_primitive_roots (κ)
  let H := fun n => Classical.choice (modelPicardCoordinates k D n (2^n) (ζ n) (prim n)
    (z.1 n) (tateModule.pow_zsmul_coe z n) (fun w => sol w n))
  let compat := modelPicardCoordinates_transition k D z ζ prim square H
  exact ⟨z, ζ, H, dyadicDualToTate (fun n => (H n).hom) compat, rep, sol, prim, square, compat,
    fun _ _ => rfl⟩

end
end Fpt.MilneConstant.ShaTate
