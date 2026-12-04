import Fpt.References.MilneConstant.ShaTowerHOne
import Fpt.References.MilneConstant.ShaEllipticDualRank
import Fpt.References.MilneConstant.ShaGeometricRestrictionImage
import Fpt.References.MilneConstant.ShaGeometricDetection
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.CurveDualTateModule

/-! Two-primary finiteness for twists with a genus-zero constant splitting
field. Here the geometric cohomology calculation suffices to kill all monodromy. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open AlgebraicGeometry.Scheme.EtaleTorsor Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq
set_option quotPrecheck false

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "κ" => separableClosure k (SeparableClosure D)
local instance genusZeroAlgebra : Algebra (κ) (geometricConstantExtension k D (SeparableClosure D)) :=
  constantAlgebra (K:=D) (κ)
local notation "M" => geometricCurveModel k D
local notation "A" => GeometricPoints (constantModel D)
local instance genusZeroClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local instance genusZeroTwo : NeZero (2:(κ)) := ⟨by
  have : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
  intro eq
  have := (CharP.cast_eq_zero_iff (κ) 3 2).mp eq
  omega⟩
local instance genusZeroPower (n : ℕ) : NeZero ((2^n:ℕ):(κ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  infer_instance
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian

set_option maxHeartbeats 850000 in
/-- Over an arithmetic field with genus-zero geometric model, no nonzero
compatible tower of locally soluble constant elliptic torsors exists. -/
theorem constantSha_tate_subsingleton_of_genus_zero (genus : (M).toBase.genus = 0) :
    Subsingleton (tateModule 2 (absoluteSha k (constantModel D))) := by
  apply (subsingleton_iff_forall_eq 0).2
  intro t
  let : IsConnectedCurve (M).toBase := isConnectedCurve (k:=(κ)) (X:=(M).C)
  let : Smooth (M).toBase := SmoothOfRelativeDimension.smooth 1 _
  have zeroH (n : ℕ) : Subsingleton (cyclicHOne (M).C (2^n)) := by
    obtain ⟨e⟩ := IsCurve.nonempty_addEquiv_sheafH_constantZMod_one (M).toBase (2^n) (NeZero.ne _)
    rw [genus, Nat.mul_zero] at e
    exact e.injective.subsingleton
  let : (constantModel D).IsElliptic := shortModel_elliptic one_ne_zero
  have div (_ : ℕ) (x : A) : ∃ y : A, (2:ℤ) • y = x := by
    obtain ⟨y,hy⟩ := Fpt.MilneGoodReduction.geometric_doubling (constantModel D) x
    exact ⟨y,(natCast_zsmul y 2).trans hy⟩
  let divide := fun (n : ℕ) (x : A) (_ : (2:ℤ)^n • x = 0) => div n x
  obtain ⟨basis⟩ := constant_geometric_tate_rank_two D
  obtain ⟨z,H,rep,coords⟩ := constantSha_hOneLimit k D t
  apply (constantSha_zero_iff_trivial_geometric_representative k t).2
  refine ⟨z,rep,fun h => ?_⟩
  have mem : h.1 ∈ (geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res.toMonoidHom.range :=
    (geometricCurveMap_res_image (M).ffEquiv).symm ▸ h.2
  obtain ⟨σ,hσ⟩ := mem
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext n
  let x := torsionValue n (z.1 n) (tateModule.pow_zsmul_coe z n)
    ((geometricCurveMap (k:=k) (D:=D) (M).ffEquiv.toRingHom).res σ)
  have ann : x = 0 := by
    apply eq_of_dualCoordinate_eq divide basis n x 0
    intro i
    let u := dualCoordinate divide basis i
    have vanish := (zeroH n).elim ((H u).1 n) 0
    have char := congrFun (coords u n).symm σ
    rw [vanish, map_zero] at char
    rw [map_zero]
    exact char
  change (z.1 n).1 h.1 = 0
  rw [← hσ]
  exact congrArg Subtype.val ann

end
end Fpt.MilneConstant.ShaTate
