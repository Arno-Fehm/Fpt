import Fpt.References.MilneConstant.ShaAlgebraicMapSpan
import Fpt.References.MilneConstant.ShaTowerPicard
import Fpt.References.MilneConstant.ShaWeilCurveMapFinite
import WeilConjectures.AlgebraicGeometry.Curve.CoherentSheaf
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

/-! For the actual arithmetic constant curve it suffices to realize its
Picard homomorphisms, up to an integer, by a finite sum of pullbacks of
morphisms to a model of the elliptic function field. -/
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
theorem subsingleton_constantSha_of_picard_pullbacks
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
        (∀ i, IsDominant (q i)) ∧ (∀ i, (q i).IsOver (Spec (.of (κ)))) ∧
        ∀ n (T : Submodule.torsionBy ℤ (W).toAffine.Point ((2^n:ℕ):ℤ)),
          d • ((H n).hom (arithmeticWeilTest (M).ffEquiv n (prim n) (NeZero.ne _) T)).val =
            ∑ i, (c i).appr n • (Pic.mapHom (q i)).toAdditive ((ellipticPointPicard W Y T.val).val)) :
    Subsingleton (tateModule 2 (absoluteSha k (constantModel D))) := by
  apply subsingleton_constantSha_of_point_character_span k
  intro z sol
  obtain ⟨ζ,prim,square⟩ := exists_dyadic_primitive_roots (κ)
  let H := fun n => Classical.choice (modelPicardCoordinates k D n (2^n) (ζ n) (prim n)
    (z.1 n) (tateModule.pow_zsmul_coe z n) (fun w => sol w n))
  obtain ⟨m,q,d,c,hd,dom,hbase,eq⟩ := realization z sol ζ prim square H
  let : ∀ i, IsDominant (q i) := dom
  let : ∀ i, (q i).IsOver (Spec (.of (κ))) := hbase
  let : ∀ i, IsFinite (q i) := fun i => finite_curveMap_of_dominant (k:=(κ)) (q i)
  let : Smooth Y.toBase := SmoothOfRelativeDimension.smooth 1 Y.toBase
  let : IsRegular Y.C := IsRegular.of_smooth Y.toBase
  let : ∀ y : Y.C, ValuationRing (Y.C.presheaf.stalk y) := Scheme.valuationRing_stalk_of_smoothOfRelativeDimension_one Y.toBase
  let : ∀ i, Flat (q i) := fun i => (q i).flat_of_isDominant_of_valuationRing
  have hC : TauCeti.IsFunctionField (κ) (F) :=
    (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff (κ) (X:=(M).C)).mpr
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (M).toBase 1)
  refine ⟨d,hd,zsmul_mem_point_span_of_picard_pullbacks (M).C (M).ffEquiv hC rfl Y q _ d c
    (fun n => (ζ n:(κ)ˣ)) prim (fun _ => NeZero.ne _) ?_⟩
  intro n T
  let φ := arithmeticWeilTest (M).ffEquiv n (prim n) (NeZero.ne _) T
  obtain ⟨f,hf⟩ := (H n).represent φ
  exact ⟨f,(congrArg (fun u => d • Subtype.val u) hf).symm.trans (eq n T)⟩

end
end Fpt.MilneConstant.ShaTate
