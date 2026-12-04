import Fpt.References.MilneConstant.ShaWeilTateCoordinates
import Fpt.References.MilneConstant.ShaArithmeticWeilCoordinates
import Fpt.References.MilneConstant.ShaTowerJacobian
import Fpt.References.MilneConstant.ShaGeometricRestrictionImage
import Fpt.References.MilneConstant.ShaGeometricDetection
import Fpt.References.MilneConstant.ShaKummerCharacterDetection

/-! The canonical elliptic Tate map for arithmetic Tate–Shafarevich classes.
Its coordinates use the actual Weil pairing over the geometric constants. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq
set_option quotPrecheck false

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "c₀" => algebraicClosure k D
local notation "Δ" => geometricConstantExtension k D S
local notation "A" => GeometricPoints (constantModel D)
local notation "W" => constantModel (κ)
local notation "E" => (W).toAffine.Point
local instance arithmeticWeilAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance arithmeticWeilScalar : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance arithmeticWeilClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local instance arithmeticWeilChar : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
local instance arithmeticWeilDecider : DecidableEq (κ) := Classical.decEq (κ)
local instance arithmeticWeilElliptic : (W).IsElliptic := shortModel_elliptic one_ne_zero
local instance arithmeticWeilTwo : NeZero (2:(κ)) := ⟨by
  intro eq
  have := (CharP.cast_eq_zero_iff (κ) 3 2).mp eq
  omega⟩
local instance arithmeticWeilPower (n : ℕ) : NeZero ((2^n:ℕ):(κ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  infer_instance
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local notation "M" => geometricCurveModel k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "F" => Scheme.functionField (M).C
local notation "Ω" => SeparableClosure (F)
local instance arithmeticWeilBase : (M₀).C.Over (Spec (.of (c₀))) := ⟨(M₀).toBase⟩
local instance arithmeticWeilFunction : Algebra (κ) (F) := (M).toBase.functionFieldConstants.toAlgebra
local instance arithmeticWeilClosure : Algebra (κ) (Ω) := (geometricConstantMap k D).toAlgebra
local instance arithmeticWeilTower : IsScalarTower (κ) (F) (Ω) := IsScalarTower.of_algebraMap_eq' rfl

/-- View an arithmetic torsion point as a point of the constant elliptic
curve, with the exponent in the form used by the Weil pairing. -/
def geometricWeilLevel (n : ℕ) :
    JacobianTate.torsion A n →+ Submodule.torsionBy ℤ (E) ((2^n:ℕ):ℤ) :=
  let g := arithmeticTorsionOverConstants («κ»:=(κ)) (M).ffEquiv n
  AddMonoidHom.mk' (fun x => ⟨(g x).val,by
    change ((2^n:ℕ):ℤ) • (g x).val = 0
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (show (2:ℤ)^n • (g x).val = 0 from (g x).2)⟩)
    (fun x y => Subtype.ext (congrArg Subtype.val (map_add g x y)))

omit [CharP D 3] in
theorem geometricWeilLevel_double (n : ℕ) (x : JacobianTate.torsion A (n+1)) :
    (geometricWeilLevel k D n (doubleTorsion n x)).val = (2:ℕ) • (geometricWeilLevel k D (n+1) x).val := by
  exact (arithmeticTorsionOverConstants_double («κ»:=(κ)) (M).ffEquiv n x).trans (natCast_zsmul _ 2)

def geometricWeilCharacter (n : ℕ) (ζ : rootsOfUnity (2^n) (κ)) (prim : IsPrimitiveRoot (ζ:(κ)ˣ) (2^n))
    (u : JacobianTate.torsion (E) n) : JacobianTate.torsion A n →+ ZMod (2^n) :=
  (weilCoordinate (W) (NeZero.ne _) prim (weilTorsionLevel (W) n u)).comp (geometricWeilLevel k D n)

omit [CharP D 3] in
/-- On the arithmetic module, equality in every integral Weil coordinate
detects equality of the original finite torsion points. -/
theorem geometricWeilCharacter_detect (n : ℕ) (ζ : rootsOfUnity (2^n) (κ))
    (prim : IsPrimitiveRoot (ζ:(κ)ˣ) (2^n)) {x y : JacobianTate.torsion A n}
    (eq : ∀ u : tateModule 2 (E),
      geometricWeilCharacter k D n ζ prim (tateModule.coordTorsion u n) x =
      geometricWeilCharacter k D n ζ prim (tateModule.coordTorsion u n) y) : x = y := by
  have val : geometricWeilLevel k D n x = geometricWeilLevel k D n y := by
    apply weilCoordinate_detect (W) (NeZero.ne _) prim
    intro T
    obtain ⟨u,rfl⟩ := exists_coordWeilTorsion (W) (NeZero.ne _) n T
    exact eq u
  apply (arithmeticTorsionOverConstants («κ»:=(κ)) (M).ffEquiv n).injective
  exact Subtype.ext (congrArg Subtype.val val)

omit [CharP D 3] in
/-- Comparison with an algebraic divisor map can be checked on the integral
elliptic Tate module. Equal Picard classes on its coordinates imply equality
of the actual arithmetic monodromy characters. -/
theorem integralWeilPicard_detect (n : ℕ) (ζ : rootsOfUnity (2^n) (κ))
    (prim : IsPrimitiveRoot (ζ:(κ)ˣ) (2^n)) (x y : Galois (F) → JacobianTate.torsion A n)
    (f : ∀ u : tateModule 2 (E), KummerFunction (M).C.div (geometricConstantMap k D ((ζ:(κ)ˣ):κ))
      (fun σ => geometricWeilCharacter k D n ζ prim (tateModule.coordTorsion u n) (x σ)))
    (g : ∀ u : tateModule 2 (E), KummerFunction (M).C.div (geometricConstantMap k D ((ζ:(κ)ˣ):κ))
      (fun σ => geometricWeilCharacter k D n ζ prim (tateModule.coordTorsion u n) (y σ)))
    (eq : ∀ u, ShaExt.geometricUnramifiedPowersEquivPic (K:=(κ)) (M).C (2^n) (NeZero.ne _)
      (QuotientAddGroup.mk' _ (f u).function) = ShaExt.geometricUnramifiedPowersEquivPic (K:=(κ))
        (M).C (2^n) (NeZero.ne _) (QuotientAddGroup.mk' _ (g u).function)) : x = y := by
  funext σ
  apply geometricWeilCharacter_detect k D n ζ prim
  intro u
  have root := (IsPrimitiveRoot.coe_units_iff.mpr prim).map_of_injective (algebraMap (κ) (F)).injective
  exact congrFun (((f u).class_eq_iff root (g u)).1
    ((ShaExt.geometricUnramifiedPowersEquivPic (K:=(κ)) (M).C (2^n) (NeZero.ne _)).injective (eq u))) σ

set_option maxHeartbeats 850000 in
/-- If the Picard coordinates vanish on all integral Weil tests, then the
arithmetic Tate–Shafarevich class itself is zero. -/
theorem sha_zero_of_Weil_picard_zero (t : tateModule 2 (absoluteSha k (constantModel D)))
    (z : tateModule 2 (cocycles (Galois D) A))
    (rep : ∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel D)).range (z.1 n) = (t.1 n).1)
    (ζ : (n : ℕ) → rootsOfUnity (2^n) (κ)) (prim : ∀ n, IsPrimitiveRoot (ζ n:(κ)ˣ) (2^n))
    (H : (n : ℕ) → PicardCoordinates («κ»:=(κ)) (M).C (2^n) (geometricConstantMap k D ((ζ n:(κ)ˣ):κ))
      (modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n)))
    (zero : ∀ (u : tateModule 2 (E)) n,
      ((H n).hom (geometricWeilCharacter k D n (ζ n) (prim n) (tateModule.coordTorsion u n))).1.toMul = 1) :
    t = 0 := by
  have localZero (n : ℕ) (σ : Galois (F)) :
      torsionValue n (z.1 n) (tateModule.pow_zsmul_coe z n)
        ((geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res σ) = 0 := by
    apply geometricWeilCharacter_detect k D n (ζ n) (prim n)
    intro u
    let φ := geometricWeilCharacter k D n (ζ n) (prim n) (tateModule.coordTorsion u n)
    obtain ⟨f,hf⟩ := (H n).represent φ
    obtain ⟨g,hg⟩ := (H n).represent 0
    have eq : (H n).hom φ = (H n).hom 0 := by
      rw [map_zero]
      exact Subtype.ext (Additive.toMul.injective (zero u n))
    rw [hf,hg] at eq
    have root := (IsPrimitiveRoot.coe_units_iff.mpr (prim n)).map_of_injective (algebraMap (κ) (F)).injective
    have char := ((f.class_eq_iff root g).1
      ((ShaExt.geometricUnramifiedPowersEquivPic (K:=(κ)) (M).C (2^n) (NeZero.ne _)).injective eq))
    rw [map_zero]
    exact congrFun char σ
  apply (constantSha_zero_iff_trivial_geometric_representative k t).2
  refine ⟨z,rep,fun h => ?_⟩
  have mem : h.1 ∈ (geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res.toMonoidHom.range :=
    (geometricCurveMap_res_image (M).ffEquiv).symm ▸ h.2
  obtain ⟨σ,hσ⟩ := mem
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext n
  change (z.1 n).1 h.1 = 0
  rw [← hσ]
  exact congrArg Subtype.val (localZero n σ)

set_option maxHeartbeats 1300000 in
/-- Every Tate–Shafarevich class yields an integral linear map from the
constant elliptic Tate module to the arithmetic Jacobian's geometric Tate
module. All its finite coordinates are the divided-divisor classes of the
original arithmetic cocycles evaluated in the elliptic Weil pairing. -/
theorem constantSha_weil_jacobian :
    ∃ (J : Over (Spec (.of (c₀)))) (_ : CommGrpObj J)
      (repJ : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J)
      (e : picardZero (κ) (M).C ≃*
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) ⟶ J))
      (s : Galois D) (r : ℤ), r ≠ 1 ∧ IsProper J.hom ∧
      SmoothOfRelativeDimension (Scheme.arithmeticGenus (c₀) (M₀).C) J.hom ∧
      GeometricallyIntegral J.hom ∧ IsPicardZeroMul _ repJ ∧
      (∀ a : κ, geometricConstantRestriction k D s a = a^(Nat.card (c₀)^2)) ∧
      (∀ n (x : A), (2:ℤ)^n • x = 0 → s • x = r • x) ∧
      ∀ t : tateModule 2 (absoluteSha k (constantModel D)),
      ∃ (z : tateModule 2 (cocycles (Galois D) A))
        (ζ : (n : ℕ) → rootsOfUnity (2^n) (κ))
        (prim : ∀ n, IsPrimitiveRoot (ζ n : (κ)ˣ) (2^n))
        (H : (n : ℕ) → PicardCoordinates («κ» := (κ)) (M).C (2^n)
          (geometricConstantMap k D ((ζ n : (κ)ˣ):κ))
          (modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n)))
        (L : tateModule 2 (E) →ₗ[ℤ_[2]] tateModule 2 (Additive
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) ⟶ J))),
        (∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel D)).range (z.1 n) = (t.1 n).1) ∧
        (∀ n, (ζ (n+1):(κ)ˣ)^2 = (ζ n:(κ)ˣ)) ∧
        (∀ u n, (e.symm ((L u).1 n).toMul).1 =
          ((H n).hom (geometricWeilCharacter k D n (ζ n) (prim n) (tateModule.coordTorsion u n))).1.toMul) ∧
        (∀ u n, specAlgEquivOver (geometricConstantRestriction k D s) ≫ ((L u).1 n).toMul =
          (r • (L u).1 n).toMul) ∧
        (∀ u n, specAlgEquivOver (geometricConstantRestriction k D s) ≫ ((L u).1 n).toMul =
          ((L (tateModule.map (constantCoefficientAction (geometricConstantRestriction k D s).toRingHom) u)).1 n).toMul) ∧
        (L = 0 → t = 0) := by
  obtain ⟨J,gJ,repJ,e,s,r,hr,proper,smooth,integral,picard,scalar,power,points,produce⟩ :=
    constantSha_jacobian_eigenspace k D
  refine ⟨J,gJ,repJ,e,s,r,hr,proper,smooth,integral,picard,power,scalar,fun t => ?_⟩
  obtain ⟨z,ζ,H,P,rep,prim,square,coords,eigen⟩ := produce t
  let χ := weilTateDual (W) (NeZero.ne _) ζ prim square (geometricWeilLevel k D) (geometricWeilLevel_double k D)
  let L := linearOfAddTate (P.comp χ)
  refine ⟨z,ζ,prim,H,L,rep,square,fun u n => coords (χ u) n,fun u n => eigen (χ u) n,?_,?_⟩
  · intro u n
    let f := constantCoefficientAction (geometricConstantRestriction k D s).toRingHom
    have a : tateModule.map f u = r • u := by
      apply Subtype.ext
      funext n
      let act (dec : DecidableEq (κ)) := letI : DecidableEq (κ) := dec; r • u.val n
      exact (points (u.val n)).trans (congrArg act (Subsingleton.elim
        (fun a b : κ => a.instDecidableEq b) (Classical.decEq (κ))))
    have b : L (tateModule.map f u) = r • L u := (congrArg L a).trans (map_zsmul L r u)
    exact (eigen (χ u) n).trans (congrArg (fun v => (v.val n).toMul) b.symm)
  · intro eq
    apply sha_zero_of_Weil_picard_zero k D t z rep ζ prim H
    intro u n
    have h := coords (χ u) n
    change (e.symm ((L u).1 n).toMul).1 = _ at h
    rw [eq] at h
    exact h.symm.trans (congrArg Subtype.val e.symm.map_one)

end
end Fpt.MilneConstant.ShaTate
