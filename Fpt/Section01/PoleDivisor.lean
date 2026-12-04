import Fpt.References.GeometricBaseChange
import Fpt.Section01.HeightDepth

/-! The geometric pole divisor of a rational function on the projective
line. Its degree equals the height used in §1.2. -/
namespace Fpt
open Polynomial
open scoped Classical
noncomputable section
variable {k : Type*} [Field k]

/-- Multiplicity in the pole divisor, using normalized orders. -/
def Place.poleOrder (P : Place k) (x : RatFunc k) : ℕ := (WithZero.log (P.val x)).toNat

private theorem geometric_polynomial_value (t : k) {f : Polynomial k} (hf : f ≠ 0) :
    (geometricPlace (k := k) t).val (algebraMap k[X] (RatFunc k) f) =
      WithZero.exp (-(f.rootMultiplicity t : ℤ)) := by
  let P : Place k := geometricPlace t
  obtain ⟨h,he,ht⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf t
  have hlin : P.val (algebraMap k[X] (RatFunc k) (X-C t)) = WithZero.exp (-1 : ℤ) :=
    geometricPlace_simple t (by simp) (by simp)
  have hunit : P.val (algebraMap k[X] (RatFunc k) h) = 1 :=
    geometricPlace_unit t (by simpa [← dvd_iff_isRoot,IsRoot.def] using
      (show ¬ h.IsRoot t from fun hr => ht (dvd_iff_isRoot.mpr hr)))
  calc
    P.val (algebraMap k[X] (RatFunc k) f) =
        P.val (algebraMap k[X] (RatFunc k) ((X-C t)^(f.rootMultiplicity t)*h)) := congrArg _ (congrArg _ he)
    _ = _ := by rw [map_mul,map_mul,map_pow,map_pow,hunit,mul_one,hlin,← WithZero.exp_nsmul]; congr 1; simp

/-- Finite poles are precisely the roots of the reduced denominator, with
their geometric multiplicity. -/
theorem geometric_poleOrder [PerfectField k] {L : Type*} [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] (t : L) (x : RatFunc k) :
    (geometricPlace (k := k) t).poleOrder x = (x.denom.map (algebraMap k L)).rootMultiplicity t := by
  by_cases hx : x = 0
  · simp [hx,Place.poleOrder,rootMultiplicity_eq_zero (show ¬ (1 : L[X]).IsRoot t by simp)]
  let i := algebraMap k L
  let A := x.num.map i
  let B := x.denom.map i
  have ha : A ≠ 0 := Polynomial.map_ne_zero (RatFunc.num_ne_zero hx)
  have hb : B ≠ 0 := Polynomial.map_ne_zero x.denom_ne_zero
  have hab : IsCoprime A B := x.isCoprime_num_denom.map (Polynomial.mapRingHom i)
  have hAB : A.rootMultiplicity t = 0 ∨ B.rootMultiplicity t = 0 := by
    by_cases ht : A.IsRoot t
    · right
      apply rootMultiplicity_eq_zero
      intro ht'
      obtain ⟨r,s,hrs⟩ := hab
      have hv := congrArg (Polynomial.eval t) hrs
      simp [ht.eq_zero,ht'.eq_zero] at hv
    · exact Or.inl (rootMultiplicity_eq_zero ht)
  have e := congrArg (liftConstants i) x.num_div_denom
  simp only [map_div₀,liftConstants_poly] at e
  unfold Place.poleOrder
  rw [← geometricPlace_lift t x,← e,map_div₀,geometric_polynomial_value t ha,
    geometric_polynomial_value t hb,← WithZero.exp_sub,WithZero.log_exp]
  change (-(A.rootMultiplicity t : ℤ) - -(B.rootMultiplicity t : ℤ)).toNat = B.rootMultiplicity t
  omega

theorem infinity_poleOrder (x : RatFunc k) :
    Place.poleOrder (none : Place k) x = x.num.natDegree-x.denom.natDegree := by
  by_cases hx : x=0
  · simp [hx,Place.poleOrder]
  change (WithZero.log (RatFunc.inftyValuationDef k x)).toNat = _
  rw [RatFunc.inftyValuation_of_nonzero k hx,WithZero.log_exp,RatFunc.intDegree]
  omega

/-- The support at finite points is the geometric zero set of the
denominator. Infinity contributes the positive part of the degree difference. -/
theorem height_eq_pole_divisor_degree [PerfectField k] (x : RatFunc k) :
    height x = (∑ t ∈ (x.denom.map (algebraMap k (AlgebraicClosure k))).roots.toFinset,
      (geometricPlace (k := k) t).poleOrder x) + Place.poleOrder (none : Place k) x := by
  classical
  simp only [geometric_poleOrder,← count_roots,Multiset.toFinset_sum_count_eq,
    IsAlgClosed.card_roots_eq_natDegree,natDegree_map,infinity_poleOrder,height]
  omega

end
end Fpt
