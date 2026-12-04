import Fpt.Section03.CharThree.FormalKernel
import Fpt.References.MorganNormIntersection

/-! Lifting residue points and identifying the local Kummer quotient at
good reduction. In characteristic three the derivative in the x-coordinate
of x³-ax+b-y² is the unit -a for the models considered here. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace Fpt.EllipticReduction WeierstrassCurve IsLocalRing

variable {k : Type} [Field k] [CharP k 3] (P : Place k)
local notation "K" => FieldAt P
local notation "O" => integers (FieldAt P)

omit [CharP k 3] in
/-- Integral coefficients of the short model reduce coefficientwise. -/
theorem reduction_short (a b : O)
    [(shortModel (a:K) (b:K)).IsMinimal O] :
    (shortModel (a:K) (b:K)).reduction O = shortModel (residue O a) (residue O b) := by
  let W := shortModel (a:K) (b:K)
  let W₀ : WeierstrassCurve O := ⟨0,0,0,-a,b⟩
  have hW : integralModel O W=W₀ := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective O K)
    change (integralModel O W).map (algebraMap O K)=W₀.map (algebraMap O K)
    rw [show (integralModel O W).map (algebraMap O K)=W from baseChange_integralModel_eq O W]
    ext <;> simp [W,W₀,shortModel] <;> rfl
  change (integralModel O W).map (residue O) = _
  rw [hW]
  ext <;> simp [W₀,shortModel]

/-- Good reduction is onto on points at an arbitrary completed place, for
all short models with unit a and integral b. -/
theorem short_reduction_surjective
    [DecidableEq K] [DecidableEq (ResidueField O)]
    (a b : K) (ha : Valued.v a=1) (hb : Valued.v b≤1)
    [(shortModel a b).HasGoodReduction O] :
    Function.Surjective (reductionHom O (shortModel a b)) := by
  let : CharP K 3 := ((inclusion P).charP_iff_charP 3).mp inferInstance
  let A : O := ⟨a,ha.le⟩
  let B : O := ⟨b,hb⟩
  let W := shortModel a b
  let ρ := residue O
  have ha₀ : a≠0 := fun h => by simp [h] at ha
  have : W.IsElliptic := shortModel_elliptic (b:=b) ha₀
  have hred : W.reduction O=shortModel (ρ A) (ρ B) := reduction_short P A B
  rintro (_ | ⟨x,y,hxy⟩)
  · exact ⟨0,rfl⟩
  obtain ⟨r,hr⟩ := residue_surjective (R:=O) x
  obtain ⟨t,ht⟩ := residue_surjective (R:=O) y
  change ρ r=x at hr
  change ρ t=y at ht
  have eqr : y^2=x^3-ρ A*x+ρ B := by
    have he : (W.reduction O).toAffine.Equation x y := hxy.1
    rw [hred,Affine.equation_iff] at he
    simpa [shortModel,sub_eq_add_neg] using he
  let f : O[X] := X^3+(C (-A)*X+C (B-t^2))
  have hm : f.Monic := monic_X_pow_add (degree_linear_lt.trans (by norm_num))
  have hsmall : Valued.v ((f.eval r : O):K)<1 := by
    apply (residue_zero_iff _).mp
    change ρ (f.eval r)=0
    rw [show f.eval r = r^3+(-A*r+(B-t^2)) by
      simp only [f,eval_add,eval_pow,eval_X,eval_mul,eval_C]]
    simp only [map_add,map_mul,map_neg,map_sub,map_pow,hr,ht]
    linear_combination -eqr
  have hder : Valued.v ((f.derivative.eval r : O):K)=1 := by
    have hc : (3:O)=0 := Subtype.ext (CharP.cast_eq_zero K 3)
    have df : f.derivative=C (3:O)*X^2+C (-A) := by
      simp only [f,derivative_add,derivative_X_pow,derivative_mul,derivative_C,derivative_X,
        zero_mul,zero_add,mul_one,add_zero]
      rfl
    have he : f.derivative.eval r = -A := by rw [df,hc]; simp
    rw [he]
    change Valued.v (-a)=1
    rwa [Valuation.map_neg]
  obtain ⟨u,hu,hur⟩ := hensel K (uniformizer P) f hm r hsmall hder
  have eqO : t^2=u^3-A*u+B := by
    have he : u^3+(-A*u+(B-t^2))=0 := by simpa [f,Polynomial.IsRoot.def] using hu
    linear_combination -he
  have hpoint : W.toAffine.Nonsingular (u:K) (t:K) := by
    apply W.toAffine.equation_iff_nonsingular.mp
    rw [Affine.equation_iff]
    have he := congrArg (fun q : O => (q:K)) eqO
    simpa [W,shortModel,A,B,sub_eq_add_neg] using he
  have hX : (IsDiscreteValuationRing.maximalIdeal O).valuation K (u:K)≤1 := by
    rw [dvr_valuation_eq]
    exact u.property
  have hY : (IsDiscreteValuationRing.maximalIdeal O).valuation K (t:K)≤1 := by
    rw [dvr_valuation_eq]
    exact t.property
  obtain ⟨_,hredPoint⟩ := WeierstrassCurve.reducePoint_some O W hpoint hX hY
  have hx : ρ u=x := by
    rw [←hr]
    exact sub_eq_zero.mp (by rw [←map_sub]; exact (residue_zero_iff _).mpr hur)
  have hcu : WeierstrassCurve.reduceCoord O (u:K)=ρ u :=
    WeierstrassCurve.ReducePointAddPort.reduceCoord_algebraMap O u
  have hct : WeierstrassCurve.reduceCoord O (t:K)=ρ t :=
    WeierstrassCurve.ReducePointAddPort.reduceCoord_algebraMap O t
  refine ⟨.some _ _ hpoint,?_⟩
  change WeierstrassCurve.reducePoint_alt O W (.some (u:K) (t:K) hpoint)=.some x y hxy
  rw [hredPoint,Affine.Point.some.injEq]
  exact ⟨hcu.trans hx,hct.trans ht⟩

/-- For a ramified quadratic norm, preservation of residue points upstairs
gives transversality at good reduction. Both residue lifting and divisibility
of the formal group are supplied by the completion. -/
theorem norm_range_of_reduces_to_double
    [DecidableEq K] [DecidableEq (ResidueField O)]
    (a b : K) (ha : Valued.v a=1) (hb : Valued.v b≤1)
    [(shortModel a b).HasGoodReduction O]
    {M : Type*} [AddCommGroup M]
    (norm : M →+ (shortModel a b).toAffine.Point)
    (incl : (shortModel a b).toAffine.Point →+ M)
    (red' : M →+ ((shortModel a b).reduction O).toAffine.Point)
    (reduce_norm : ∀ x, reductionHom O (shortModel a b) (norm x)=2 • red' x)
    (norm_incl : ∀ y, norm (incl y)=2 • y) :
    norm.range=(nsmulAddMonoidHom (α:=(shortModel a b).toAffine.Point) 2).range :=
  Morgan.norm_image_eq_doubles norm incl (reductionHom O (shortModel a b)) red'
    (short_reduction_surjective P a b ha hb) reduce_norm norm_incl
    (double_reduction_kernel P a b (fun e => by simp [e] at ha) ha.le)

end
end Fpt.CharThree
