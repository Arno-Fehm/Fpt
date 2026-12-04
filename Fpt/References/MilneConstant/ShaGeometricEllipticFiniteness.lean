import Fpt.References.MilneConstant.ShaSplitPicardRealization
import Fpt.References.MilneConstant.ShaEllipticModelTate
import Fpt.References.MilneConstant.ShaProjectivePullbackStability
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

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
local instance genusOneWeilAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance genusOneWeilScalar : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance genusOneWeilClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local instance genusOneWeilChar : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
local instance genusOneWeilDecider : DecidableEq (κ) := Classical.decEq (κ)
local instance genusOneWeilElliptic : (W).IsElliptic := shortModel_elliptic one_ne_zero
local instance genusOneWeilTwo : NeZero (2:(κ)) := ⟨by
  intro eq
  have := (CharP.cast_eq_zero_iff (κ) 3 2).mp eq
  omega⟩
local instance genusOneWeilPower (n : ℕ) : NeZero ((2^n:ℕ):(κ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  infer_instance
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local notation "M" => geometricCurveModel k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "F" => Scheme.functionField (M).C
local notation "Ω" => SeparableClosure (F)
local instance genusOneWeilBase : (M₀).C.Over (Spec (.of (c₀))) := ⟨(M₀).toBase⟩
local instance genusOneWeilFunction : Algebra (κ) (F) := (M).toBase.functionFieldConstants.toAlgebra
local instance genusOneWeilClosure : Algebra (κ) (Ω) := (geometricConstantMap k D).toAlgebra
local instance genusOneWeilTower : IsScalarTower (κ) (F) (Ω) := IsScalarTower.of_algebraMap_eq' rfl

local notation "T" => tateModule 2
local notation "G" => Additive (M).C.Pic
local notation "R" => ℤ_[2]

set_option maxHeartbeats 800000 in
/-- A collection of actual curve morphisms whose pullbacks split the given
Frobenius eigensubmodule up to isogeny supplies the full geometric condition.
All composites with supersingular endomorphisms are automatic. -/
theorem splitPicardEigenspace_of_curve_factors (s : Galois D) (r : ℤ)
    {m d : ℕ} (hd : d ≠ 0) (q : Fin m → (M).C ⟶ (W).projModel)
    [∀ l, IsDominant (q l)] [∀ l, (q l).IsOver (Spec (.of (κ)))]
    (a : Fin m → T (G) →ₗ[R] T (E))
    (split : ∀ t : T (G), tateModule.map (Pic.mapHom
      (geometricModelAction k D (geometricConstantRestriction k D s)).hom).toAdditive t = r • t →
      (d:R) • t = ∑ l, tateModule.map (curvePullbackPoint (W) (projectiveWeierstrassModel (W))
        (M).C (q l)) (a l t)) :
    SplitPicardEigenspace k D (projectiveWeierstrassModel (W)) s r := by
  let Y := projectiveWeierstrassModel (W)
  let b := fun l => curvePullbackPoint (W) Y (M).C (q l)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1:(κ)) zero_lt_two
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hx; exact neg_one_ne_zero hx.symm
  let i := Units.mk0 x hx0
  have hi : (i:κ)^2 = -1 := hx
  refine ⟨m,d,a,b,i,hi,hd,split,?_⟩
  intro l g hg
  have stab := supersingularEndomorphisms_preserve_pullbacks (M).C i hi hg
  have mem : tateModule.map (ℓ:=2) (b l) ∈ picardPullbackSpan (W) Y (M).C := by
    apply Submodule.subset_span
    exact ⟨⟨q l,inferInstance,inferInstance⟩,rfl⟩
  exact stab _ mem

set_option maxHeartbeats 1300000 in
/-- For a function field whose smooth geometric curve is the supersingular
elliptic curve, every two-primary locally trivial Tate tower is zero. -/
theorem constantSha_tate_of_supersingular_elliptic_model
    (q : (M).C ≅ (W).projModel) [q.hom.IsOver (Spec (.of (κ)))] :
    Subsingleton (T (absoluteSha k (constantModel D))) := by
  let Y := projectiveWeierstrassModel (W)
  let e := ellipticModelTateEquiv (W) Y q
  obtain ⟨s,r,_,scalar,cyclo⟩ := exists_geometric_scalar_cyclotomic k D
  apply constantSha_of_split_picard_eigenspace k D Y s r scalar cyclo
  apply splitPicardEigenspace_of_curve_factors k D s r (m:=1) (d:=1) one_ne_zero
    (fun _ => q.hom) (fun _ => e.symm.toLinearMap)
  intro t _
  simp only [Nat.cast_one,one_smul,Fin.sum_univ_one,LinearEquiv.coe_coe]
  exact (e.apply_symm_apply t).symm

set_option maxHeartbeats 450000 in
/-- The same result applies to every geometric Weierstrass model with
`j = 0`, the supersingular elliptic case in characteristic three. -/
theorem constantSha_tate_of_elliptic_model_j_zero
    (V : WeierstrassCurve (κ)) [V.IsElliptic] (hj : V.j = 0)
    (q : (M).C ≅ V.projModel) [q.hom.IsOver (Spec (.of (κ)))] :
    Subsingleton (T (absoluteSha k (constantModel D))) := by
  have hw : (W).j = 0 := shortModel_j (1:(κ)) 0
  obtain ⟨c,hc⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (W) V (hw.trans hj.symm)
  let θ := variableChangeSchemeIso (W) V c hc
  let : θ.hom.IsOver (Spec (.of (κ))) := ⟨variableChangeSchemeIso_over (W) V c hc⟩
  exact constantSha_tate_of_supersingular_elliptic_model k D (q ≪≫ θ)

end
end Fpt.MilneConstant.ShaTate

