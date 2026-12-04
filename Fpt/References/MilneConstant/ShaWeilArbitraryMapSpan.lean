import Fpt.References.MilneConstant.ShaGeometricAlgebraicRealization
import Fpt.References.MilneConstant.ShaWeilDominantSum

/-! The finite Picard realization criterion allows all morphisms of geometric curves. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois FunctionField Fpt.Kummer Fpt.MilneConstant.ShaExt
noncomputable section
set_option quotPrecheck false
attribute [local instance] Classical.decEq
variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
    [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
    [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "Δ" => geometricConstantExtension k D S
local notation "A" => GeometricPoints (constantModel D)
local notation "W" => constantModel (κ)
local instance : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local instance : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
local instance : DecidableEq (κ) := Classical.decEq (κ)
local instance : NeZero (2:(κ)) := ⟨by
  intro h
  have := (CharP.cast_eq_zero_iff (κ) 3 2).mp h
  omega⟩
local instance (n : ℕ) : NeZero ((2^n:ℕ):(κ)) := by rw [Nat.cast_pow,Nat.cast_ofNat]; infer_instance
attribute [local instance] modelArithmeticElliptic modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local notation "M" => geometricCurveModel k D
local notation "F" => Scheme.functionField (M).C
local notation "Ω" => SeparableClosure (F)
local instance : Algebra (κ) (F) := (M).toBase.functionFieldConstants.toAlgebra
local instance : Algebra (κ) (Ω) := (geometricConstantMap k D).toAlgebra
local instance : IsScalarTower (κ) (F) (Ω) := IsScalarTower.of_algebraMap_eq' rfl

set_option maxHeartbeats 1300000 in
theorem subsingleton_constantSha_of_arbitrary_picard_pullbacks
    (Y : AlgebraicCurve.CurveModel (κ) (W).toAffine.FunctionField)
    (realization : ∀ z : tateModule 2 (cocycles (Galois D) A),
      (∀ (w : AlgebraicCurve.Place k D) (n : ℕ), ∃ P,
        geometricCoboundary ((constantModel D).map (completionInclusion w)) P =
          (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles (z.1 n)) →
      ∀ (ζ : (n : ℕ) → rootsOfUnity (2^n) (κ)) (prim : ∀ n, IsPrimitiveRoot (ζ n:(κ)ˣ) (2^n)),
      (∀ n, (ζ (n+1):(κ)ˣ)^2 = (ζ n:(κ)ˣ)) →
      ∀ H : (n : ℕ) → PicardCoordinates («κ»:=(κ)) (M).C (2^n) (geometricConstantMap k D ((ζ n:(κ)ˣ):κ))
        (modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n)),
      ∃ (m : ℕ) (q : Fin m → ((M).C ⟶ Y.C)) (d : ℤ) (c : Fin m → ℤ_[2]), d ≠ 0 ∧
        (∀ i, (q i).IsOver (Spec (.of (κ)))) ∧
        ∀ n (T : Submodule.torsionBy ℤ (W).toAffine.Point ((2^n:ℕ):ℤ)),
          d • ((H n).hom (arithmeticWeilTest (M).ffEquiv n (prim n) (NeZero.ne _) T)).val =
            ∑ i, (c i).appr n • (Pic.mapHom (q i)).toAdditive ((ellipticPointPicard W Y T.val).val)) :
    Subsingleton (tateModule 2 (absoluteSha k (constantModel D))) := by
  apply subsingleton_constantSha_of_picard_pullbacks k D Y
  intro z sol ζ prim square H
  obtain ⟨m,q,d,c,hd,hbase,eq⟩ := realization z sol ζ prim square H
  obtain ⟨s,g,b,dom,hg,hs⟩ := exists_dominant_picard_sum q c hbase
  exact ⟨s,g,d,b,hd,dom,hg,fun n T => (eq n T).trans (hs n _)⟩

end
end Fpt.MilneConstant.ShaTate

