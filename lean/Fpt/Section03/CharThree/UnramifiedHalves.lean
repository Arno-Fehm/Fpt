import Fpt.Section03.General.InertiaReduction
import Fpt.Section03.CharThree.GoodReduction

/-! Good reduction forces inertia to fix all halves of rational points.
A nonidentity point killed by two has ordinate zero and integral abscissa,
so the kernel of reduction contains no such point. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.LocalRamification Fpt.EllipticGalois Fpt.EllipticReduction
open WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {L : Type} {Γ : Type*} [Field L] [CharP L 3] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation L Γ) [IsDiscreteValuationRing v.integer]

theorem short_goodReduction {a b : L} (ha : v a=1) (hb : v b≤1) :
    (shortModel a b).HasGoodReduction v.integer := by
  let R := v.integer
  let W := shortModel a b
  let : WeierstrassCurve.IsIntegral R W := by
    apply WeierstrassCurve.isIntegral_of_exists_lift
    · exact ⟨0,map_zero _⟩
    · exact ⟨0,map_zero _⟩
    · exact ⟨0,map_zero _⟩
    · exact ⟨⟨-a,by rw [Valuation.mem_integer_iff,v.map_neg,ha]⟩,rfl⟩
    · exact ⟨⟨b,hb⟩,rfl⟩
  apply goodReduction_of_unit_discriminant W
  rw [shortModel_discriminant,map_pow,(normalized_unit_iff v a).mpr ha,one_pow]

/-- Good reduction is injective on the two-torsion of a short integral model. -/
theorem no_two_in_reduction_kernel {a b : L} (ha : v a≤1) (hb : v b≤1)
    [(shortModel a b).HasGoodReduction v.integer] (T : (shortModel a b).toAffine.Point)
    (ht : 2 • T=0) (hred : reductionHom v.integer (shortModel a b) T=0) : T=0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hyneg : y=(shortModel a b).toAffine.negY x y := by
      by_contra hn
      rw [two_nsmul,Point.add_self_of_Y_ne hn] at ht
      exact Point.some_ne_zero _ ht
    change y= -y-0*x-0 at hyneg
    have h2 : (2:L)≠0 := by
      rw [show (2:L)= -1 by linear_combination (CharP.cast_eq_zero L 3)]
      exact neg_ne_zero.mpr one_ne_zero
    have hy : y=0 := (mul_eq_zero.mp (show (2:L)*y=0 by linear_combination hyneg)).resolve_left h2
    subst y
    have eqn := (equation_iff _ _).mp h.1
    change 0^2+0*x*0+0*0=x^3+0*x^2+(-a)*x+b at eqn
    have hc : x^3=a*x-b := by linear_combination -eqn
    have hx : v x≤1 := by
      by_contra! hn
      have ub : (v x)^3≤v x := calc
        (v x)^3 = v (a*x-b) := by rw [←map_pow,hc]
        _ ≤ max (v (a*x)) (v b) := v.map_sub _ _
        _ ≤ v x := max_le (by
          rw [map_mul]
          calc
            v a*v x ≤ 1*v x := by gcongr
            _ = v x := one_mul _) (hb.trans hn.le)
      have hp := pow_lt_pow_right₀ hn (show 1<3 by decide)
      exact (not_lt_of_ge ub) (by simpa using hp)
    exact False.elim (((reducePoint_some_eq_zero_iff v.integer (shortModel a b) h).mp hred)
      ((normalized_le_one_iff v x).mpr hx))

variable {K : Type} [Field K] [Algebra K L]
variable (hv : ∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x)=v x)

/-- Every inertia element fixes every half of a rational point, in any
finite-level extension at which the integral curve retains good reduction. -/
theorem inertia_fixes_half {a b : K} (ha : v (algebraMap K L a)=1) (hb : v (algebraMap K L b)≤1)
    (Q : Points (shortModel a b) L) (hQ : ∀ g : L ≃ₐ[K] L, g • (2 • Q)=2 • Q)
    (σ : inertia v hv) : σ.val • Q=Q := by
  let W := shortModel a b
  let E := W.baseChange L
  let a' := algebraMap K L a
  let b' := algebraMap K L b
  have hE : E=shortModel a' b' := shortModel_map _ _ _
  let : E.HasGoodReduction v.integer := by rw [hE]; exact short_goodReduction v ha hb
  let f : Points W L →+ (E.reduction v.integer).toAffine.Point := reductionHom v.integer E
  let T : Points W L := σ.val • Q-Q
  have h₂ : 2 • T=0 := by
    change 2 • (σ.val • Q-Q)=0
    rw [nsmul_sub,←smul_comm σ.val (2:ℕ),hQ,sub_self]
  have hr : f T=0 := by
    change f (σ.val • Q-Q)=0
    rw [map_sub,show f (σ.val • Q)=f Q from reduce_inertia v hv W σ Q,sub_self]
  have inj (E' : WeierstrassCurve L) (he : E'=shortModel a' b') [E'.HasGoodReduction v.integer]
      (x : E'.toAffine.Point) (hx : 2 • x=0) (hrx : reductionHom v.integer E' x=0) : x=0 := by
    subst E'
    exact no_two_in_reduction_kernel v ha.le hb x hx hrx
  exact sub_eq_zero.mp (inj E hE T h₂ hr)

end
end Fpt.CharThree
