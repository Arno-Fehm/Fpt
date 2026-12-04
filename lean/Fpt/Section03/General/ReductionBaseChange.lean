import Fpt.Section03.General.InertiaReduction

/-! Compatibility of the good-reduction homomorphism with extension
of valued fields. The integral model and its special fibre both
base-change coefficientwise. -/
namespace Fpt.EllipticReduction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open WeierstrassCurve.ReducePointAddPort
attribute [local instance] Classical.decEq

variable {K L : Type*} [Field K] [Field L]

/-- The additive map on points along an arbitrary field homomorphism. -/
def pointMap (f : K →+* L) (W : WeierstrassCurve K) :
    W.toAffine.Point →+ (W.map f).toAffine.Point := by
  letI := f.toAlgebra
  exact Point.baseChange (W':=W.toAffine) K L

theorem pointMap_some (f : K →+* L) (W : WeierstrassCurve K) {x y : K}
    (h : W.toAffine.Nonsingular x y) :
    ∃ H, pointMap f W (.some x y h)=.some (f x) (f y) H := ⟨_,rfl⟩

theorem pointMap_bijective (e : K ≃+* L) (W : WeierstrassCurve K) :
    Function.Bijective (pointMap e.toRingHom W) := by
  let := e.toRingHom.toAlgebra
  constructor
  · exact Point.map_injective (W':=W.toAffine) (Algebra.ofId K L)
  · rintro (_ | ⟨x,y,h⟩)
    · exact ⟨0,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact ⟨.some x y ((W.toAffine.baseChange_nonsingular (Algebra.ofId K L).injective ..).mp h),rfl⟩

/-- Transport along equality of Weierstrass models. Coordinates are unchanged. -/
def pointCongr {W V : WeierstrassCurve K} (h : W=V) : W.toAffine.Point ≃+ V.toAffine.Point :=
  h ▸ AddEquiv.refl _

theorem pointCongr_some {W V : WeierstrassCurve K} (e : W=V) {x y : K}
    (h : W.toAffine.Nonsingular x y) :
    pointCongr e (.some x y h)=.some x y (e ▸ h) := by cases e; rfl

variable {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
variable (v : Valuation K Γ) (w : Valuation L Δ)
variable [IsDiscreteValuationRing v.integer] [IsDiscreteValuationRing w.integer]
variable (f : K →+* L) (i : v.integer →+* w.integer)
    (hi : ∀ x : v.integer, (i x:L)=f (x:K))

include hi in
private theorem integralModel_map (W : WeierstrassCurve K) [W.IsMinimal v.integer]
    [(W.map f).IsMinimal w.integer] :
    (integralModel v.integer W).map i=integralModel w.integer (W.map f) := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective w.integer L)
  apply Eq.trans _ (baseChange_integralModel_eq w.integer (W.map f)).symm
  change ((integralModel v.integer W).map i).map (algebraMap w.integer L)=W.map f
  rw [WeierstrassCurve.map_map,show (algebraMap w.integer L).comp i=f.comp (algebraMap v.integer K) from RingHom.ext hi,
    ←WeierstrassCurve.map_map]
  change ((integralModel v.integer W).baseChange K).map f=_
  rw [baseChange_integralModel_eq]

variable (j : ResidueField v.integer →+* ResidueField w.integer)
    (hj : ∀ x : v.integer, j (residue _ x)=residue _ (i x))

include hi hj in
/-- Special fibres agree over the residue-field extension. -/
theorem reduction_map (W : WeierstrassCurve K) [W.IsMinimal v.integer] [(W.map f).IsMinimal w.integer] :
    (W.reduction v.integer).map j=(W.map f).reduction w.integer := by
  change ((integralModel v.integer W).map (residue v.integer)).map j=
    (integralModel w.integer (W.map f)).map (residue w.integer)
  rw [←integralModel_map v w f i hi W,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
  exact congrArg (integralModel v.integer W).map (RingHom.ext hj)

/-- Reducing a point after extending the field agrees with extending
its reduction. An integral point retains its reduced coordinates and
a point in the formal group stays in the formal group. -/
theorem reduction_pointMap (int : ∀ x, w (f x)≤1 ↔ v x≤1)
    (W : WeierstrassCurve K) [W.HasGoodReduction v.integer] [(W.map f).HasGoodReduction w.integer]
    (P : W.toAffine.Point) :
    reductionHom w.integer (W.map f) (pointMap f W P) =
      pointCongr (reduction_map v w f i hi j hj W)
        (pointMap j (W.reduction v.integer) (reductionHom v.integer W P)) := by
  cases P with
  | zero => exact (pointCongr (reduction_map v w f i hi j hj W)).map_zero.symm
  | some x y hn =>
    obtain ⟨H,he⟩ := pointMap_some f W hn
    rw [he]
    let ν := (IsDiscreteValuationRing.maximalIdeal v.integer).valuation K
    let μ := (IsDiscreteValuationRing.maximalIdeal w.integer).valuation L
    have hvw (z : K) : μ (f z)≤1 ↔ ν z≤1 := by
      rw [Fpt.LocalRamification.normalized_le_one_iff,Fpt.LocalRamification.normalized_le_one_iff,int]
    have coord (z : K) (hz : ν z≤1) :
        reduceCoord w.integer (f z)=j (reduceCoord v.integer z) := by
      let r : v.integer := ⟨z,(Fpt.LocalRamification.normalized_le_one_iff v z).mp hz⟩
      calc
        _ = reduceCoord w.integer (algebraMap w.integer L (i r)) := congrArg _ (hi r).symm
        _ = residue _ (i r) := reduceCoord_algebraMap _ _
        _ = j (residue _ r) := (hj r).symm
        _ = _ := congrArg j (reduceCoord_algebraMap v.integer r).symm
    by_cases hx : ν x≤1
    · have hy := valuation_le_one_of_equation v.integer W hn.1 hx
      obtain ⟨_,h₁⟩ := reducePoint_some v.integer W hn hx hy
      obtain ⟨_,h₂⟩ := reducePoint_some w.integer (W.map f) H ((hvw x).mpr hx) ((hvw y).mpr hy)
      simp only [reductionHom_apply,h₁,h₂]
      obtain ⟨_,h₃⟩ := pointMap_some j (W.reduction v.integer) _
      rw [h₃,pointCongr_some,Point.some.injEq]
      exact ⟨coord x hx,coord y hy⟩
    · simp only [reductionHom_apply]
      rw [(reducePoint_some_eq_zero_iff v.integer W hn).mpr hx,
        (reducePoint_some_eq_zero_iff w.integer (W.map f) H).mpr (fun h => hx ((hvw _).mp h))]
      exact (pointCongr (reduction_map v w f i hi j hj W)).map_zero.symm

end
end Fpt.EllipticReduction
