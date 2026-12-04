import Fpt.References.MilneTate.KummerIndexAbscissa
import Fpt.References.MilneGoodReduction.GoodReductionTorsion
import Mathlib.RingTheory.Henselian

/-! Hensel lifting the duplication quartic at its simple unit root
gives a half of every point near infinity on an integral model. -/
namespace Fpt.MilneTate
noncomputable section
open Fpt.EllipticGalois Fpt.MilneGoodReduction IsLocalRing Polynomial WeierstrassCurve
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- In the coordinate u=xt, the duplication quartic reduces to
t⁴-t³ when x has a pole. Its simple root t=1 lifts. -/
theorem henselian_half_abscissa (v : Valuation K Γ)
    [HenselianRing v.integer (maximalIdeal v.integer)] (E : WeierstrassCurve K)
    [E.IsIntegral v.integer] {x : K} (hx : 1 < v x) :
    ∃ u : K, v u = v x ∧ u^4-E.b₄*u^2-2*E.b₆*u-E.b₈ =
      x*(4*u^3+E.b₂*u^2+2*E.b₄*u+E.b₆) := by
  let R := v.integer
  let M := integralModel R E
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hsmall : v (x⁻¹) < 1 := by rw [map_inv₀,inv_lt_one₀ (zero_lt_one.trans hx)]; exact hx
  let r : R := ⟨x⁻¹,hsmall.le⟩
  have hr : residue R r = 0 := by
    rw [residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact fun h => hsmall.ne ((Valuation.integer.integers v).one_of_isUnit h)
  let A := M.b₂*r + M.b₄*r^2
  let B := 2*M.b₄*r^2 + 2*M.b₆*r^3
  let C₀ := M.b₆*r^3 + M.b₈*r^4
  let F : R[X] := X^4 + (-X^3 - C A * X^2 - C B * X - C C₀)
  have hm : F.Monic := by apply monic_X_pow_add; compute_degree; decide
  have hmod : F.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [F,A,B,C₀,hr]
  have hder : residue R (F.derivative.eval 1) = 1 := by
    have d : F.derivative.eval 1 = 1-2*A-B := by simp [F]; ring
    rw [d]
    simp [A,B,hr]
  obtain ⟨z,hz,hnear⟩ := HenselianRing.is_henselian F hm 1 hmod
    (show IsUnit (residue R (F.derivative.eval 1)) by rw [hder]; exact isUnit_one)
  have hu : IsUnit z := by
    apply isUnit_of_map_unit (residue R)
    rw [← residue_eq_zero_iff] at hnear
    simp only [map_sub,map_one,sub_eq_zero] at hnear
    rw [hnear]; exact isUnit_one
  have he : z^4+(-z^3-A*z^2-B*z-C₀) = 0 := by simpa [F,IsRoot.def] using hz
  have he' := congrArg (algebraMap R K) he
  simp only [map_add,map_sub,map_neg,map_pow,map_mul,map_ofNat,map_zero,
    A,B,C₀,M,integralModel_b₂_eq,integralModel_b₄_eq,integralModel_b₆_eq,integralModel_b₈_eq] at he'
  change (z:K)^4+(-(z:K)^3-(E.b₂*x⁻¹+E.b₄*(x⁻¹)^2)*(z:K)^2-
    (2*E.b₄*(x⁻¹)^2+2*E.b₆*(x⁻¹)^3)*(z:K)-(E.b₆*(x⁻¹)^3+E.b₈*(x⁻¹)^4)) = 0 at he'
  have h4 : (4:K) = 1 := by linear_combination CharP.cast_eq_zero K 3
  have vz : v (z:K) = 1 := (Valuation.integer.integers v).one_of_isUnit hu
  refine ⟨x*(z:K),by rw [map_mul,vz,mul_one],?_⟩
  rw [h4]
  field_simp at he'
  linear_combination he'

end
end Fpt.MilneTate
