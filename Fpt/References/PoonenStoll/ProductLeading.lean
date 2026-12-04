import Fpt.References.PoonenStoll.AngularEvaluationChart
import Fpt.References.PoonenStoll.ProductPullback

/-! On the product of two elliptic curves, evaluation of an addition
pullback at the origin of the second factor is the original rational
function on the first factor. The generic point avoids the zeros and
poles of every nonzero function from the ground curve. -/

namespace Fpt.PoonenStoll.ProductPullback
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction AngularComponent Polynomial
open scoped WeierstrassCurve.Affine Polynomial.Bivariate nonZeroDivisors
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 850000
variable {K : Type*} [Field K] (W : WeierstrassCurve K)
local notation "R" => W.toAffine.CoordinateRing
local notation "F" => W.toAffine.FunctionField
local notation "V" => (W.toAffine⁄F)

private theorem generic_chart (p q : K[X]) :
    algebraMap R F (affineChart W p q) =
      (p.map (algebraMap K F)).eval (xCoord W) + yCoord W * (q.map (algebraMap K F)).eval (xCoord W) := by
  have h : (aeval (xCoord W)).toRingHom = (algebraMap R F).comp (AdjoinRoot.of W.toAffine.polynomial) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply]
      exact IsScalarTower.algebraMap_apply K R F c
    · exact aeval_X (xCoord W)
  have eval (P : K[X]) : algebraMap R F (algebraMap K[X] R P) = (P.map (algebraMap K F)).eval (xCoord W) := by
    change algebraMap R F (AdjoinRoot.of W.toAffine.polynomial P) = _
    calc
      _ = (aeval (xCoord W) : K[X] →ₐ[K] F) P := (DFunLike.congr_fun h P).symm
      _ = _ := by rw [eval_map, aeval_def]
  change algebraMap R F (p • 1 + q • CoordinateRing.mk W.toAffine Y) = _
  simp only [Algebra.smul_def, map_add, map_mul, mul_one, eval]
  exact congrArg (_ + ·) (mul_comm _ _)

variable [W.IsElliptic]
local instance : (V).IsElliptic := inferInstanceAs (W.map (algebraMap K F)).IsElliptic

theorem leading_addition (f : F) (hf : f ≠ 0) : functionLeading V (addition W f) = f := by
  have h : (V).Nonsingular (xCoord W) (yCoord W) :=
    (equation_iff_nonsingular_of_Δ_ne_zero (show (V).Δ ≠ 0 from (V).Δ'.ne_zero)).mp (genericEquation W)
  obtain ⟨p,q,c,d,hn,hd,repr⟩ := exists_affineChart_fraction W f hf
  let j := algebraMap K F
  let n := affineChart V (p.map j) (q.map j)
  let den := affineChart V (c.map j) (d.map j)
  have value (a b : K[X]) : affineValue V h (affineChart V (a.map j) (b.map j)) =
      algebraMap R F (affineChart W a b) :=
    (affineValue_affineChart V h _ _).trans (generic_chart W _ _).symm
  have nz (a b : K[X]) (ab : a ≠ 0 ∨ b ≠ 0) : affineValue V h (affineChart V (a.map j) (b.map j)) ≠ 0 := by
    rw [value]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ((affineChart_ne_zero_iff W _ _).mpr ab)
  have eq := functionLeading_translate_fraction V h n den (nz p q hn) (nz c d hd)
  have ext : second W f = algebraMap (V).CoordinateRing (ProductField W) n / algebraMap (V).CoordinateRing (ProductField W) den := by
    exact (congrArg (second W) repr).trans ((_root_.map_div₀ (second W) _ _).trans
      (congrArg₂ (· / ·) (extendFunction_affineChart W j rfl p q) (extendFunction_affineChart W j rfl c d)))
  change functionLeading V (translateFunction V (EllipticFunction.genericPoint W) (second W f)) = f
  exact (congrArg (fun u => functionLeading V (translateFunction V (EllipticFunction.genericPoint W) u)) ext).trans
    (eq.trans ((congrArg₂ (· / ·) (value p q) (value c d)).trans repr.symm))

end
end Fpt.PoonenStoll.ProductPullback
