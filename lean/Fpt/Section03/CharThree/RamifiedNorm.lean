import Fpt.Section03.General.ReductionBaseChange
import Fpt.Section03.General.QuadraticInertia
import Fpt.Section03.CharThree.ResidueReduction
import Fpt.Section03.CharThree.GoodReduction

/-! Morgan's ramified norm calculation for the actual elliptic curves
over the completions used in §3.3. In the quadratic field K[√d] the
special fibre and its residue field are unchanged. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.CompletedPlace Fpt.EllipticReduction Fpt.RamifiedQuadratic Fpt.EllipticGalois
open WeierstrassCurve IsLocalRing
attribute [local instance] Classical.decEq
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
section Valuation
variable {K : Type} [Field K] (v₀ : Valuation K Γ) [IsDiscreteValuationRing v₀.integer]
local notation "O" => Valuation.integer v₀

variable {d : K} (hd : v₀ d=WithZero.exp (-1:ℤ))
local notation "L" => QuadraticAlgebra K d 0
local notation "w₀" => valuation v₀ hd
local notation "𝒪L" => Valuation.integer (valuation v₀ hd)
variable [Fact (∀ r : K, r^2≠d+0*r)]

def quadraticNormSum (W : WeierstrassCurve K) (X : Points W L) : Points W L :=
  X+conjugation d • X

def quadraticInclusion (W : WeierstrassCurve K) : W.toAffine.Point →+ Points W L :=
  WeierstrassCurve.Affine.Point.baseChange (W':=W.toAffine) K L

theorem quadraticNormSum_inclusion (W : WeierstrassCurve K) (Z : W.toAffine.Point) :
    quadraticNormSum W (quadraticInclusion (d:=d) W Z)=quadraticInclusion (d:=d) W (2 • Z) := by
  have fixed : conjugation d • quadraticInclusion (d:=d) W Z=quadraticInclusion (d:=d) W Z := by
    cases Z with
    | zero => rfl
    | some x y hn =>
      change WeierstrassCurve.Affine.Point.some _ _ _=WeierstrassCurve.Affine.Point.some _ _ _
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨(conjugation d).commutes x,(conjugation d).commutes y⟩
  change quadraticInclusion (d:=d) W Z+conjugation d • quadraticInclusion (d:=d) W Z=quadraticInclusion (d:=d) W (2 • Z)
  rw [fixed,map_nsmul,two_nsmul]

/-- Base change to this ramified quadratic extension preserves good reduction. -/
theorem ramified_goodReduction (W : WeierstrassCurve K) [W.HasGoodReduction O] :
    (W.baseChange L).HasGoodReduction 𝒪L := by
  let f := algebraMap K L
  let i := extendInteger v₀ hd
  have hcomp : (algebraMap 𝒪L L).comp i=f.comp (algebraMap O K) := RingHom.ext (fun _ => rfl)
  let : (W.baseChange L).IsIntegral 𝒪L := by
    refine ⟨(integralModel O W).map i,?_⟩
    change W.map f=((integralModel O W).map i).map (algebraMap 𝒪L L)
    rw [WeierstrassCurve.map_map,hcomp,←WeierstrassCurve.map_map]
    exact congrArg (fun U : WeierstrassCurve K => U.map f) (baseChange_integralModel_eq O W).symm
  apply goodReduction_of_unit_discriminant
  apply (Fpt.LocalRamification.normalized_unit_iff w₀ _).mpr
  change w₀ ((W.map f).Δ)=1
  rw [WeierstrassCurve.map_Δ,value_base,
    (Fpt.LocalRamification.normalized_unit_iff v₀ W.Δ).mp (HasGoodReduction.goodReduction (R:=O)),one_pow]

include hd in
/-- A base-field point is a norm from K[√d] exactly when it is twice a
base-field point. Here the norm is written as the sum of a point and its
quadratic conjugate, in the actual extension point group. -/
theorem ramified_norm_of_reduction (W : WeierstrassCurve K) [W.HasGoodReduction O]
    (onto : Function.Surjective (reductionHom O W))
    (formal : ∀ X ∈ (reductionHom O W).ker, ∃ T ∈ (reductionHom O W).ker, (2:ℕ) • T=X)
    (Y : W.toAffine.Point) :
    (∃ X : Points W L, quadraticInclusion W Y=quadraticNormSum W X) ↔
      ∃ Z : W.toAffine.Point, (2:ℕ) • Z=Y := by
  let f := algebraMap K L
  let inc : W.toAffine.Point →+ Points W L := quadraticInclusion W
  let i := extendInteger v₀ hd
  let j := (residueEquiv v₀ hd).symm
  have baseGood : (W.baseChange L).HasGoodReduction 𝒪L := ramified_goodReduction v₀ hd W
  have mapGood : (W.map f).HasGoodReduction 𝒪L := baseGood
  let R := reductionHom O W
  let R' : Points W L →+ ((W.map f).reduction 𝒪L).toAffine.Point :=
    reductionHom 𝒪L (W.map f)
  have hi (z : O) : (i z:L)=f (z:K) := rfl
  have hj (z : O) : j (residue O z)=residue 𝒪L (i z) := by
    apply (residueEquiv v₀ hd).injective
    exact (residueEquiv v₀ hd).apply_symm_apply _
  let special := pointCongr (reduction_map v₀ w₀ f i hi j.toRingHom hj W)
  let E : (W.reduction O).toAffine.Point ≃+ ((W.map f).reduction 𝒪L).toAffine.Point :=
    (AddEquiv.ofBijective _ (pointMap_bijective j (W.reduction O))).trans special
  have compat (Z : W.toAffine.Point) : R' (inc Z)=E (R Z) := by
    have int (z : K) : w₀ (f z)≤1 ↔ v₀ z≤1 := by
      rw [value_base]
      exact ⟨fun h => le_of_not_gt (fun hh => (one_lt_pow₀ hh (by decide : 2≠0)).not_ge h),
        pow_le_one₀ zero_le⟩
    have h := reduction_pointMap v₀ w₀ f i hi j.toRingHom hj int W Z
    have inc_eq : (inc Z : (W.map f).toAffine.Point)=pointMap f W Z := by cases Z <;> rfl
    change reductionHom 𝒪L (W.map f) (inc Z)=special (pointMap j.toRingHom (W.reduction O) (R Z))
    rw [inc_eq]
    exact h
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨U,hU⟩ := onto (E.symm (R' X))
    have hu : E (R U)=R' X := (congrArg E hU).trans (E.apply_symm_apply _)
    have hred : R (Y-2 • U)=0 := by
      apply E.injective
      rw [map_zero,map_sub,map_nsmul,map_sub,map_nsmul,←compat Y,hX,
        show R' (quadraticNormSum W X)=R' X+R' X from
          (R'.map_add X (conjugation d • X : Points W L)).trans
            (congrArg (fun z => R' X+z) (reduction_conjugation v₀ hd W X)),hu,two_nsmul,sub_self]
    obtain ⟨T,_,hT⟩ := formal _ hred
    exact ⟨T+U,by rw [nsmul_add,hT,sub_add_cancel]⟩
  · rintro ⟨Z,rfl⟩
    exact ⟨inc Z,(quadraticNormSum_inclusion W Z).symm⟩

end Valuation

variable {k : Type} [Field k] [CharP k 3] (P : Place k)
local notation "K" => FieldAt P
local notation "L" d => QuadraticAlgebra (FieldAt P) d 0

/-- For the good short model at a completion, the image of the norm
from the ramified quadratic extension is exactly the subgroup of doubles. -/
theorem ramified_norm_iff_double {d : K} (hd : Valued.v d=WithZero.exp (-1:ℤ))
    [Fact (∀ r : K, r^2≠d+0*r)] (a b : K) (ha : Valued.v a=1) (hb : Valued.v b≤1)
    [(shortModel a b).HasGoodReduction (integers K)] (Y : (shortModel a b).toAffine.Point) :
    (∃ X : Points (shortModel a b) (L d),
      quadraticInclusion (shortModel a b) Y=quadraticNormSum (shortModel a b) X) ↔
      ∃ Z : (shortModel a b).toAffine.Point, (2:ℕ) • Z=Y :=
  ramified_norm_of_reduction Valued.v hd (shortModel a b) (short_reduction_surjective P a b ha hb)
    (double_reduction_kernel P a b (fun h => by simp [h] at ha) ha.le) Y

end
end Fpt.CharThree
