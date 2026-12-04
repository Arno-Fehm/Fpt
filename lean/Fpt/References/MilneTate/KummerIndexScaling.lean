import Fpt.References.MilneGoodReduction.GoodReductionTorsion

/-! Clearing denominators by x↦d²x and y↦d³y is an isomorphism of the
actual groups of Weierstrass points. We use scaling only, so no restriction
on the characteristic is necessary. -/
namespace Fpt.MilneTate
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K]

def scaledModel (E : WeierstrassCurve K) (d : K) : WeierstrassCurve K :=
  ⟨d*E.a₁,d^2*E.a₂,d^3*E.a₃,d^4*E.a₄,d^6*E.a₆⟩

private theorem scaled_elliptic (E : WeierstrassCurve K) [E.IsElliptic] {d : K} (hd : d ≠ 0) :
    (scaledModel E d).IsElliptic := by
  have h : (scaledModel E d).Δ = d^12*E.Δ := by
    unfold WeierstrassCurve.Δ b₂ b₄ b₆ b₈ scaledModel
    ring
  exact ⟨h ▸ (mul_ne_zero (pow_ne_zero _ hd) E.isUnit_Δ.ne_zero).isUnit⟩

private theorem scaled_equation (E : WeierstrassCurve K) {d : K} (hd : d ≠ 0) (x y : K) :
    (scaledModel E d).toAffine.Equation (d^2*x) (d^3*y) ↔ E.toAffine.Equation x y := by
  rw [Affine.equation_iff,Affine.equation_iff]
  change (d^3*y)^2+(d*E.a₁)*(d^2*x)*(d^3*y)+(d^3*E.a₃)*(d^3*y) =
    (d^2*x)^3+(d^2*E.a₂)*(d^2*x)^2+(d^4*E.a₄)*(d^2*x)+d^6*E.a₆ ↔ _
  have e : d^6*(y^2+E.a₁*x*y+E.a₃*y) = d^6*(x^3+E.a₂*x^2+E.a₄*x+E.a₆) ↔
      y^2+E.a₁*x*y+E.a₃*y = x^3+E.a₂*x^2+E.a₄*x+E.a₆ := mul_right_inj' (pow_ne_zero 6 hd)
  convert e using 1 <;> ring

private def scaleMap (E : WeierstrassCurve K) [E.IsElliptic] {d : K} (hd : d ≠ 0) :
    E.toAffine.Point → (scaledModel E d).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (d^2*x) (d^3*y) (by
    let := scaled_elliptic E hd
    exact (scaledModel E d).toAffine.equation_iff_nonsingular.mp ((scaled_equation E hd x y).mpr h.1))

private theorem scale_bijective (E : WeierstrassCurve K) [E.IsElliptic] {d : K} (hd : d ≠ 0) :
    Function.Bijective (scaleMap E hd) := by
  constructor
  · rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,w,h'⟩) e
    · rfl
    · cases e
    · cases e
    · obtain ⟨hx,hy⟩ := Point.some.inj e
      obtain rfl : x = u := mul_left_cancel₀ (pow_ne_zero _ hd) hx
      obtain rfl : y = w := mul_left_cancel₀ (pow_ne_zero _ hd) hy
      rfl
  · rintro (_ | ⟨u,w,h⟩)
    · exact ⟨0,rfl⟩
    · have h₁ : d^2*(u/d^2)=u := by field_simp
      have h₂ : d^3*(w/d^3)=w := by field_simp
      have hn : E.toAffine.Nonsingular (u/d^2) (w/d^3) := by
        apply E.toAffine.equation_iff_nonsingular.mp
        apply (scaled_equation E hd _ _).mp
        simpa only [h₁,h₂] using h.1
      exact ⟨.some _ _ hn,by change Point.some _ _ _ = Point.some u w h; simp only [h₁,h₂]⟩

private theorem scaled_neg (E : WeierstrassCurve K) (d x y : K) :
    (scaledModel E d).toAffine.negY (d^2*x) (d^3*y) = d^3*E.toAffine.negY x y := by
  dsimp [scaledModel,Affine.negY]; ring

variable [DecidableEq K]

private theorem scaled_slope (E : WeierstrassCurve K) {d : K} (hd : d ≠ 0) (x u y w : K) :
    (scaledModel E d).toAffine.slope (d^2*x) (d^2*u) (d^3*y) (d^3*w) =
      d*E.toAffine.slope x u y w := by
  have hx : d^2*x = d^2*u ↔ x = u := mul_right_inj' (pow_ne_zero _ hd)
  have hy : d^3*y = (scaledModel E d).toAffine.negY (d^2*u) (d^3*w) ↔ y=E.toAffine.negY u w := by
    rw [scaled_neg]; exact mul_right_inj' (pow_ne_zero _ hd)
  by_cases e : x = u
  · by_cases f : y = E.toAffine.negY u w
    · rw [slope_of_Y_eq (hx.mpr e) (hy.mpr f),slope_of_Y_eq e f,mul_zero]
    · subst u
      rw [slope_of_Y_ne rfl (hy.not.mpr f),slope_of_Y_ne rfl f,scaled_neg]
      have he : 3*(d^2*x)^2 + 2*(d^2*E.a₂)*(d^2*x) + d^4*E.a₄ - d*E.a₁*(d^3*y) =
          d^4*(3*x^2+2*E.a₂*x+E.a₄-E.a₁*y) := by ring
      change (3*(d^2*x)^2+2*(d^2*E.a₂)*(d^2*x)+d^4*E.a₄-d*E.a₁*(d^3*y)) /
        (d^3*y-d^3*E.toAffine.negY x y) = _
      rw [he,← mul_sub]
      by_cases hg : y-E.toAffine.negY x y = 0
      · simp only [hg,mul_zero,div_zero]
      · field_simp <;> ring
  · rw [slope_of_X_ne (hx.not.mpr e),slope_of_X_ne e,← mul_sub,← mul_sub]
    field_simp <;> ring

private theorem scaled_add (E : WeierstrassCurve K) [E.IsElliptic] {d : K} (hd : d ≠ 0)
    (P Q : E.toAffine.Point) : scaleMap E hd (P+Q) = scaleMap E hd P + scaleMap E hd Q := by
  cases P with
  | zero => change scaleMap E hd (0+Q)=0+scaleMap E hd Q; rw [zero_add,zero_add]
  | some x y h =>
    cases Q with
    | zero => change scaleMap E hd (_+0)=scaleMap E hd (Point.some x y h)+0; rw [add_zero,add_zero]
    | some u w h' =>
      have s : d^2*x=d^2*u ∧ d^3*y=(scaledModel E d).toAffine.negY (d^2*u) (d^3*w) ↔
          x=u ∧ y=E.toAffine.negY u w := by
        rw [scaled_neg,mul_right_inj' (pow_ne_zero 2 hd),mul_right_inj' (pow_ne_zero 3 hd)]
      by_cases eq : x=u ∧ y=E.toAffine.negY u w
      · rw [Point.add_of_Y_eq eq.1 eq.2]
        exact (Point.add_of_Y_eq (s.mpr eq).1 (s.mpr eq).2).symm
      · rw [Point.add_some eq]
        change Point.some _ _ _=Point.some _ _ _+Point.some _ _ _
        rw [Point.add_some (s.not.mpr eq),Point.some.injEq,scaled_slope E hd]
        dsimp [Affine.addY,Affine.negAddY,Affine.addX,Affine.negY,scaledModel]
        constructor <;> ring

/-- Diagonal scaling of any Weierstrass model preserves its point group. -/
def scalingEquiv (E : WeierstrassCurve K) [E.IsElliptic] {d : K} (hd : d ≠ 0) :
    E.toAffine.Point ≃+ (scaledModel E d).toAffine.Point :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (scaleMap E hd) (scaled_add E hd)) (scale_bijective E hd)

/-- Every Weierstrass equation has an integral diagonal rescaling. -/
theorem exists_integral_scaling {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (E : WeierstrassCurve K) :
    ∃ d : K, d ≠ 0 ∧ (scaledModel E d).IsIntegral v.integer := by
  classical
  let c : Finset K := {1,E.a₁,E.a₂,E.a₃,E.a₄,E.a₆}
  obtain ⟨t,_,ht⟩ := c.exists_max_image v ⟨1,by simp [c]⟩
  have ht1 : 1 ≤ v t := by simpa using ht 1 (by simp [c])
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht1
  have hc {z : K} (hz : z ∈ c) (n : ℕ) : v (t⁻¹^(n+1)*z) ≤ 1 := by
    rw [map_mul,map_pow,map_inv₀,pow_succ]
    have h₁ : (v t)⁻¹ ≤ 1 := (inv_le_one₀ (v.pos_iff.mpr ht0)).mpr ht1
    have h₂ : (v t)⁻¹ * v z ≤ 1 := by
      calc (v t)⁻¹ * v z ≤ (v t)⁻¹ * v t := mul_le_mul' le_rfl (ht _ hz)
           _ = 1 := inv_mul_cancel₀ (v.ne_zero_iff.mpr ht0)
    rw [mul_assoc]
    exact (mul_le_mul' (pow_le_one₀ zero_le h₁) h₂).trans (one_mul _).le
  refine ⟨t⁻¹,inv_ne_zero ht0,?_⟩
  apply WeierstrassCurve.isIntegral_of_exists_lift v.integer
  · refine ⟨⟨t⁻¹*E.a₁,?_⟩,rfl⟩
    change v (t⁻¹*E.a₁) ≤ 1
    simpa only [Nat.zero_add,pow_one] using hc (z:=E.a₁) (by simp [c]) 0
  · exact ⟨⟨t⁻¹^2*E.a₂,hc (by simp [c]) 1⟩,rfl⟩
  · exact ⟨⟨t⁻¹^3*E.a₃,hc (by simp [c]) 2⟩,rfl⟩
  · exact ⟨⟨t⁻¹^4*E.a₄,hc (by simp [c]) 3⟩,rfl⟩
  · exact ⟨⟨t⁻¹^6*E.a₆,hc (by simp [c]) 5⟩,rfl⟩

theorem scaledModel_isElliptic (E : WeierstrassCurve K) [E.IsElliptic] {d : K} (hd : d ≠ 0) :
    (scaledModel E d).IsElliptic := scaled_elliptic E hd

end
end Fpt.MilneTate
