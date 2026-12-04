import Fpt.Section03.General.CompletedPlace
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-! The quadratic extension obtained by adjoining a square root of a
uniformizer. Its normalized valuation is the valuation of the quadratic norm.
The two summands in the norm have valuations of different parity. -/
namespace Fpt.RamifiedQuadratic
noncomputable section
open Fpt.CompletedPlace QuadraticAlgebra IsLocalRing
variable {K : Type*} [Field K] (v : Valuation K Γ) {d : K}

private theorem even_ne_odd (x y : Γ) (hy : y≠0) :
    x^2 ≠ WithZero.exp (-1:ℤ)*y^2 := by
  intro h
  have e := congrArg WithZero.log h
  rw [WithZero.log_mul WithZero.exp_ne_zero (pow_ne_zero _ hy),WithZero.log_exp,
    WithZero.log_pow,WithZero.log_pow,nsmul_eq_mul,nsmul_eq_mul] at e
  omega

/-- Irreducibility of the defining quadratic, in the form required for
Mathlib's field structure on K[√d]. -/
theorem fieldFact (hd : v d=WithZero.exp (-1:ℤ)) : Fact (∀ r : K, r^2≠d+0*r) := by
  constructor
  intro r he
  have h := congrArg v he
  rw [zero_mul,add_zero,map_pow,hd] at h
  exact even_ne_odd (v r) 1 one_ne_zero (by simpa using h)

local notation "L" => QuadraticAlgebra K d 0

theorem value_norm (hd : v d=WithZero.exp (-1:ℤ)) (z : L) :
    v (norm z)=max ((v z.re)^2) (v d*(v z.im)^2) := by
  rw [show norm z=z.re^2-d*z.im^2 from by rw [norm_def]; ring]
  by_cases hi : z.im=0
  · simp [hi]
  have hne : v (z.re^2) ≠ v (-(d*z.im^2)) := by
    rw [v.map_neg,map_mul,map_pow,map_pow,hd]
    exact even_ne_odd _ _ ((map_ne_zero v).mpr hi)
  rw [sub_eq_add_neg,v.map_add_of_distinct_val hne,v.map_neg,map_pow,map_mul,map_pow]

private theorem value_add_sq (x y : K) :
    (v (x+y))^2 ≤ max ((v x)^2) ((v y)^2) := by
  rcases le_total (v x) (v y) with h|h
  · apply le_trans _ (le_max_right _ _)
    exact pow_le_pow_left₀ zero_le ((v.map_add ..).trans (max_eq_right h).le) _
  · apply le_trans _ (le_max_left _ _)
    exact pow_le_pow_left₀ zero_le ((v.map_add ..).trans (max_eq_left h).le) _

/-- The normalized extension of the valuation, with ramification index two. -/
def valuation (hd : v d=WithZero.exp (-1:ℤ)) : Valuation L Γ where
  toFun z := v (norm z)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by rw [map_mul,map_mul]
  map_add_le_max' x y := by
    rw [value_norm v hd,value_norm v hd,value_norm v hd,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    refine max_le ((value_add_sq v _ _).trans ?_) ?_
    · exact max_le ((le_max_left ..).trans (le_max_left ..)) ((le_max_left ..).trans (le_max_right ..))
    · apply le_trans (mul_le_mul_of_nonneg_left (value_add_sq v _ _) zero_le)
      rw [mul_max]
      exact max_le ((le_max_right ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_right ..))

@[simp] theorem value_base (hd : v d=WithZero.exp (-1:ℤ)) (x : K) :
    valuation v hd (algebraMap K L x)=(v x)^2 := by
  change v (norm (algebraMap K L x))=_
  rw [QuadraticAlgebra.norm_algebraMap,map_pow]

@[simp] theorem value_omega (hd : v d=WithZero.exp (-1:ℤ)) :
    valuation v hd (ω : L)=WithZero.exp (-1:ℤ) := by
  change v (norm (ω : L))=_
  simp [value_norm v hd,hd]

@[simp] theorem value_conjugate (hd : v d=WithZero.exp (-1:ℤ)) (z : L) :
    valuation v hd (star z)=valuation v hd z := congrArg v (norm_star z)

private theorem sq_le_one (x : Γ) : x^2≤1 ↔ x≤1 :=
  ⟨fun h => le_of_not_gt (fun hh => (one_lt_pow₀ hh (by decide : 2≠0)).not_ge h),pow_le_one₀ zero_le⟩

private theorem odd_le_one (x : Γ) : WithZero.exp (-1:ℤ)*x^2≤1 ↔ x≤1 := by
  by_cases hx : x=0
  · simp [hx]
  rw [←WithZero.exp_log hx,←WithZero.exp_nsmul,←WithZero.exp_add,
    WithZero.exp_le_one_iff,WithZero.exp_le_one_iff,nsmul_eq_mul]
  omega

/-- A+B√d is integral exactly when A and B are both integral. -/
theorem integral_iff (hd : v d=WithZero.exp (-1:ℤ)) (z : L) :
    valuation v hd z≤1 ↔ v z.re≤1 ∧ v z.im≤1 := by
  change v (norm z)≤1 ↔ _
  rw [value_norm v hd,hd,max_le_iff,sq_le_one,odd_le_one]

section Residue
variable (hd : v d=WithZero.exp (-1:ℤ))
local notation "𝒪L" => Valuation.integer (valuation v hd)

def realInteger (z : 𝒪L) : v.integer :=
  ⟨z.val.re,((integral_iff v hd z.val).mp z.property).1⟩

private def imaginaryInteger (z : 𝒪L) : v.integer :=
  ⟨z.val.im,((integral_iff v hd z.val).mp z.property).2⟩

/-- The inclusion of valuation rings in the ramified quadratic extension. -/
def extendInteger : v.integer →+* 𝒪L where
  toFun x := ⟨algebraMap K L x.val,by
    rw [Valuation.mem_integer_iff,value_base]
    exact pow_le_one₀ zero_le x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

private theorem residue_zero {E : Type*} [Field E] (w : Valuation E Γ) (z : w.integer) :
    residue w.integer z=0 ↔ w z.val<1 := by
  rw [residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

/-- Residue of A+B√d is the residue of A. -/
def residueMap : 𝒪L →+* ResidueField v.integer where
  toFun x := residue _ (realInteger v hd x)
  map_one' := (residue v.integer).map_one
  map_zero' := (residue v.integer).map_zero
  map_add' x y := (residue v.integer).map_add (realInteger v hd x) (realInteger v hd y)
  map_mul' x y := by
    have hlt : v d<1 := by rw [hd,WithZero.exp_lt_one_iff]; decide
    let D : v.integer := ⟨d,hlt.le⟩
    have hz : residue v.integer D=0 := (residue_zero _ _).mpr hlt
    have e : realInteger v hd (x*y)=realInteger v hd x*realInteger v hd y+
        D*imaginaryInteger v hd x*imaginaryInteger v hd y := rfl
    rw [e,map_add,map_mul,map_mul,map_mul,hz,zero_mul,zero_mul,add_zero]

@[simp] theorem residueMap_extend (x : v.integer) :
    residueMap v hd (extendInteger v hd x)=residue v.integer x := rfl

theorem residueMap_surjective : Function.Surjective (residueMap v hd) := by
  intro x
  obtain ⟨y,rfl⟩ := residue_surjective (R:=v.integer) x
  exact ⟨extendInteger v hd y,rfl⟩

theorem residueMap_conjugate (x : 𝒪L) :
    residueMap v hd ⟨star x.val,by change valuation v hd (star x.val)≤1; rw [value_conjugate]; exact x.property⟩=residueMap v hd x := by
  apply congrArg (residue v.integer)
  apply Subtype.ext
  change (star x.val).re=x.val.re
  simp

variable [Fact (∀ r : K, r^2≠d+0*r)]

theorem residueMap_ker : RingHom.ker (residueMap v hd)=IsLocalRing.maximalIdeal 𝒪L := by
  ext x
  rw [RingHom.mem_ker,←IsLocalRing.residue_eq_zero_iff,residue_zero]
  change residue v.integer (realInteger v hd x)=0 ↔ v (norm x.val)<1
  rw [residue_zero,value_norm v hd,max_lt_iff]
  have hdlt : v d<1 := by rw [hd,WithZero.exp_lt_one_iff]; decide
  have hi : v d*(v x.val.im)^2<1 := by
    apply lt_of_le_of_lt _ hdlt
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le ((integral_iff v hd _).mp x.property).2) (zero_le : 0≤v d)
  change v x.val.re<1 ↔ (v x.val.re)^2<1 ∧ _
  rw [and_iff_left hi]
  constructor
  · exact fun h => pow_lt_one₀ zero_le h (by decide)
  · intro h
    exact lt_of_not_ge (fun h' => h.not_ge (one_le_pow₀ h'))

/-- The quadratic field has exactly the original residue field. -/
def residueEquiv : ResidueField 𝒪L ≃+* ResidueField v.integer :=
  (Ideal.quotEquivOfEq (residueMap_ker v hd).symm).trans
    ((residueMap v hd).quotientKerEquivOfSurjective (residueMap_surjective v hd))

@[simp] theorem residueEquiv_apply (x : 𝒪L) :
    residueEquiv v hd (residue 𝒪L x)=residueMap v hd x := rfl

end Residue

end
end Fpt.RamifiedQuadratic
