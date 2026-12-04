import Fpt.References.MilneConstant.ShaKummerCyclotomic
import Fpt.References.MilneConstant.ShaSemilinearDivisor
import Fpt.References.MilneConstant.ShaConstantModelComparisonKummer
import Fpt.References.MilneConstant.ShaConstantModelComparisonScalar

/-! The Frobenius eigenspace condition on the actual arithmetic monodromy in
the geometric Picard group. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq
set_option quotPrecheck false

theorem PicardCoordinates.hom_eq {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}}
    [C.Over (Spec (.of k))] [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    {U : Type} [AddCommGroup U] {m : ℕ} [NeZero m] [NeZero (m:k)]
    {ξ : SeparableClosure C.functionField} {χ : U → Galois C.functionField → ZMod m}
    (H : PicardCoordinates (κ:=k) C m ξ χ) (u : U) (f : KummerFunction C.div ξ (χ u)) :
    H.hom u = ShaExt.geometricUnramifiedPowersEquivPic C m (NeZero.ne (m:k))
        (QuotientAddGroup.mk' _ f.function) := by
  obtain ⟨g,eq⟩ := H.represent u
  rw [eq, g.class_eq f]

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "c₀" => algebraicClosure k D
local notation "Δ" => geometricConstantExtension k D S
local instance scalarPicardAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance scalarPicardFull : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance scalarPicardClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local notation "C" => (geometricCurveModel k D).C
local notation "A" => GeometricPoints (constantModel D)

set_option maxHeartbeats 650000 in
/-- A single arithmetic Frobenius acting by `r` on elliptic torsion and by
`r²` on roots of unity acts by `r` on the Picard classes attached to the
locally soluble cocycle. This holds for every finite coordinate. -/
theorem modelPicard_scalar_frobenius (n m : ℕ) [NeZero m] [NeZero (m:κ)] (s : Galois D) (r : ℤ)
    (scalar : ∀ P : A, (2:ℤ)^n • P = 0 → s • P = r • P)
    (cyclo : ∀ u : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom u = u^(r*r))
    (ζ : (κ)ˣ) (prim : IsPrimitiveRoot ζ m) (z : cocycles (Galois D) A) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (H : PicardCoordinates («κ» := (κ)) (C) m (geometricConstantMap k D ζ.val)
      (modelScalar k D n m z tz)) (φ : JacobianTate.torsion A n →+ ZMod m) :
    (Pic.mapHom (geometricModelAction k D (geometricConstantRestriction k D s)).hom).toAdditive
        (H.hom φ).1 = r • (H.hom φ).1 := by
  let σ := geometricConstantRestriction k D s
  let γ := geometricModelAction k D σ
  let b := geometricConstantMap k D
  let c := (r*r).toNat
  have hc : (c:ℤ) = r*r := Int.toNat_of_nonneg (mul_self_nonneg r)
  have root : b (σ ζ.val) = (b ζ.val)^c := by
    have h := cyclo ζ
    rw [← hc, zpow_natCast] at h
    exact (congrArg b (congrArg (fun u : (κ)ˣ => (u:κ)) h)).trans (map_pow b ζ.val c)
  obtain ⟨f,g,pull⟩ := modelKummer_pullback_pair k D s n m ζ prim z tz localSol φ
  have eq (g' : Galois (C).functionField) : (c:ZMod m)*modelScalar k D n m z tz
      (conjugateCoordinate n m s φ) g' = modelScalar k D n m z tz (r • φ) g' := by
    have he := congrArg (fun h => modelScalar k D n m z tz h g')
      (cyclotomic_zsmul_conjugateCoordinate n m s r scalar φ)
    change (r*r) • modelScalar k D n m z tz (conjugateCoordinate n m s φ) g' = _ at he
    rw [zsmul_eq_mul, ← hc, Int.cast_natCast] at he
    exact he
  let g' := KummerFunction.changeGenerator ((IsPrimitiveRoot.coe_units_iff.mpr prim).map_of_injective b.injective)
    c root g eq
  have P := ShaExt.pullback_Kummer_picard («k» := (κ)) γ m (NeZero.ne _) f.function g'.function pull
  rw [← H.hom_eq φ f, ← H.hom_eq (r • φ) g', map_zsmul] at P
  exact P

end
end Fpt.MilneConstant.ShaTate
