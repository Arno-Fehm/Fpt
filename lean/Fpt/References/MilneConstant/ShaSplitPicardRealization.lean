import Fpt.References.MilneConstant.ShaArithmeticWeilMonodromy
import Fpt.References.MilneConstant.ShaGeometricAlgebraicRealization
import Fpt.References.MilneConstant.ShaTatePicardPullbacks
import Fpt.References.MilneConstant.ShaSupersingularTargets



/-! Finiteness from a splitting of the supersingular part of the geometric Picard Tate module.
The generators are pullbacks along morphisms of proper curves. -/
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
local instance splitWeilAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance splitWeilScalar : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance splitWeilClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local instance splitWeilChar : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
local instance splitWeilDecider : DecidableEq (κ) := Classical.decEq (κ)
local instance splitWeilElliptic : (W).IsElliptic := shortModel_elliptic one_ne_zero
local instance splitWeilTwo : NeZero (2:(κ)) := ⟨by
  intro eq
  have := (CharP.cast_eq_zero_iff (κ) 3 2).mp eq
  omega⟩
local instance splitWeilPower (n : ℕ) : NeZero ((2^n:ℕ):(κ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  infer_instance
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local notation "M" => geometricCurveModel k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "F" => Scheme.functionField (M).C
local notation "Ω" => SeparableClosure (F)
local instance splitWeilBase : (M₀).C.Over (Spec (.of (c₀))) := ⟨(M₀).toBase⟩
local instance splitWeilFunction : Algebra (κ) (F) := (M).toBase.functionFieldConstants.toAlgebra
local instance splitWeilClosure : Algebra (κ) (Ω) := (geometricConstantMap k D).toAlgebra
local instance splitWeilTower : IsScalarTower (κ) (F) (Ω) := IsScalarTower.of_algebraMap_eq' rfl

local notation "T" => tateModule 2
local notation "G" => Additive (M).C.Pic
local notation "R" => ℤ_[2]

/-- Data needed on the Frobenius eigensubmodule. The maps back to the
elliptic Tate module can be arbitrary linear projections. The maps into
the Picard group and their elliptic composites must be geometric pullbacks. -/
def SplitPicardEigenspace (Y : AlgebraicCurve.CurveModel (κ) (W).toAffine.FunctionField)
    (s : Galois D) (r : ℤ) : Prop :=
  let j := tateModule.map (ℓ:=2) (Pic.mapHom (geometricModelAction k D (geometricConstantRestriction k D s)).hom).toAdditive
  ∃ (m d : ℕ) (a : Fin m → T (G) →ₗ[R] T (E)) (b : Fin m → E →+ G)
    (i : (κ)ˣ) (hi : (i:κ)^2 = -1), d ≠ 0 ∧
    (∀ x : T (G), j x = r • x → (d:R) • x = ∑ l, tateModule.map (b l) (a l x)) ∧
    ∀ l g, g ∈ Supersingular.coordinateRingOfEndomorphisms i hi →
      tateModule.map (ℓ:=2) ((b l).comp g) ∈ picardPullbackSpan (W) Y (M).C

set_option maxHeartbeats 1300000 in
/-- It suffices to realize each Tate map with scalar Frobenius image
by curve pullbacks after clearing a denominator depending on that map. -/
theorem constantSha_of_eigenmap_pullbacks
    (Y : AlgebraicCurve.CurveModel (κ) (W).toAffine.FunctionField)
    (s : Galois D) (r : ℤ)
    (scalar : ∀ n (P : A), (2:ℤ)^n • P = 0 → s • P = r • P)
    (cyclo : ∀ u : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom u = u^(r*r))
    (realize : ∀ L : T (E) →ₗ[R] T (G),
      (∀ x, tateModule.map (Pic.mapHom (geometricModelAction k D
        (geometricConstantRestriction k D s)).hom).toAdditive (L x) = r • L x) →
      ∃ d : ℕ, d ≠ 0 ∧ (d:R) • L ∈ picardPullbackSpan (W) Y (M).C) :
    Subsingleton (T (absoluteSha k (constantModel D))) := by
  apply subsingleton_constantSha_of_picard_pullbacks k D Y
  intro z sol ζ prim square H
  let dual := dyadicDualToTate (fun n => (H n).hom)
    (modelPicardCoordinates_transition k D z ζ prim square H)
  let χ := weilTateDual (W) (NeZero.ne _) ζ prim square (geometricWeilLevel k D) (geometricWeilLevel_double k D)
  let L : T (E) →ₗ[R] T (G) := linearOfAddTate (dual.comp χ)
  let σ := geometricConstantRestriction k D s
  let j := tateModule.map (ℓ:=2) (Pic.mapHom (geometricModelAction k D σ).hom).toAdditive
  have eig (x : T (E)) : j (L x) = r • L x := by
    apply Subtype.ext
    funext n
    exact modelPicard_scalar_frobenius k D n (2^n) s r (scalar n) cyclo (ζ n) (prim n) (z.1 n)
      (tateModule.pow_zsmul_coe z n) (fun w => sol w n) (H n) ((χ x).1 n)
  obtain ⟨d,hd,inSpan⟩ := realize L eig
  obtain ⟨m',q,c,dom,hbase,eq⟩ := finite_pullbacks_of_mem (W) Y (M).C ((d:R) • L) inSpan
  refine ⟨m',q,d,c,by exact_mod_cast hd,dom,hbase,?_⟩
  intro n v
  obtain ⟨u,hu⟩ := exists_coordWeilTorsion (W) (NeZero.ne _) n v
  subst v
  have eq' := eq u n
  have co : (d:R) • L = (d:ℤ) • L :=
    (Nat.cast_smul_eq_nsmul R d L).trans (natCast_zsmul L d).symm
  rw [co] at eq'
  exact eq'

/-- A splitting on the Frobenius eigensubmodule gives one denominator
for all the Tate–Shafarevich classes. -/
theorem constantSha_of_split_picard_eigenspace
    (Y : AlgebraicCurve.CurveModel (κ) (W).toAffine.FunctionField)
    (s : Galois D) (r : ℤ)
    (scalar : ∀ n (P : A), (2:ℤ)^n • P = 0 → s • P = r • P)
    (cyclo : ∀ u : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom u = u^(r*r))
    (factor : SplitPicardEigenspace k D Y s r) :
    Subsingleton (T (absoluteSha k (constantModel D))) := by
  obtain ⟨m,d,a,b,i,hi,hd,split,geom⟩ := factor
  apply constantSha_of_eigenmap_pullbacks k D Y s r scalar cyclo
  intro L eig
  exact ⟨d,hd,Supersingular.tate_map_into_split_eigenspace _ r a b d split i hi
    (picardPullbackSpan (W) Y (M).C) geom L eig⟩

end
end Fpt.MilneConstant.ShaTate

