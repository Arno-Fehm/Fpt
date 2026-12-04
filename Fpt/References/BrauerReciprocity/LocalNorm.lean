import Fpt.Section03.General.RamifiedQuadratic
import Mathlib.FieldTheory.Finite.Basic

/-! Binary norm forms on the two generators of the square classes of a
complete discretely valued field with finite residue field of odd characteristic. -/
namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace IsLocalRing Polynomial
noncomputable section

variable {K : Type*} [Field K] (v : Valuation K Γ)
local notation "O" => v.integer
local notation "κ" => ResidueField v.integer

abbrev fieldUnit : Oˣ →* Kˣ := Units.map v.integer.subtype
abbrev residueUnit : Oˣ →* κˣ := Units.map (residue O)

theorem residue_zero_iff_value_lt_one (x : O) : residue O x = 0 ↔ v x.val < 1 := by
  rw [residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

private theorem finite_binary_norm {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2)
    (u w : Fˣ) : ∃ x y : F, (w:F) = x^2-(u:F)*y^2 := by
  let := Fintype.ofFinite F
  obtain ⟨x,y,h⟩ := FiniteField.exists_root_sum_quadratic
    (f := X^2-C (w:F)) (g := C (-(u:F))*X^2) (degree_X_pow_sub_C (by decide) _)
    (degree_C_mul_X_pow _ (neg_ne_zero.mpr u.ne_zero))
    (FiniteField.odd_card_of_char_ne_two hF)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_mul] at h
  exact ⟨x,y,by linear_combination -h⟩

/-- Every unit is a norm of the binary quadratic form belonging to another
unit. A nonzero residual solution lifts up to multiplication by a square. -/
theorem unit_binary_norm [Finite κ] (hκ : ringChar κ ≠ 2)
    (liftSq : ∀ u : Oˣ, IsSquare (residueUnit v u : κ) → IsSquare (fieldUnit v u : K))
    (u w : Oˣ) : ∃ x y : K, (fieldUnit v w : K) = x^2-(fieldUnit v u : K)*y^2 := by
  obtain ⟨x,y,h⟩ := finite_binary_norm hκ (residueUnit v u) (residueUnit v w)
  change residue O (w:O) = x^2-residue O (u:O)*y^2 at h
  obtain ⟨a,ha⟩ := residue_surjective (R:=O) x
  obtain ⟨b,hb⟩ := residue_surjective (R:=O) y
  let q : O := a^2-(u:O)*b^2
  have hr : residue O q = (residueUnit v w : κ) := by
    change residue O q = residue O (w:O)
    simpa only [q,map_sub,map_pow,map_mul,ha,hb] using h.symm
  have hu : IsUnit q := isUnit_of_map_unit (residue O) q (by rw [hr]; exact (residueUnit v w).isUnit)
  let c := w / hu.unit
  have hc : residueUnit v c = 1 := by
    rw [show residueUnit v c = residueUnit v w / residueUnit v hu.unit from map_div _ _ _, div_eq_one]
    exact Units.ext (by change residue O (w:O) = residue O (hu.unit:O); rw [hu.unit_spec]; exact hr.symm)
  obtain ⟨t,ht⟩ := liftSq c (by rw [hc]; exact ⟨1,by simp⟩)
  have wh : (fieldUnit v w : K) = (fieldUnit v c : K)*((a:K)^2-(fieldUnit v u : K)*(b:K)^2) := by
    have eq : w = c * hu.unit := (div_mul_cancel w hu.unit).symm
    have ee := congrArg (fun z : Oˣ => (z.val : K)) eq
    change ((w:O):K) = ((c:O):K)*((a:K)^2-((u:O):K)*(b:K)^2)
    rw [Units.val_mul,Subring.coe_mul,hu.unit_spec] at ee
    exact ee
  exact ⟨t*(a:K),t*(b:K),by rw [wh,ht]; ring⟩

/-- A unit is a norm from a ramified quadratic uniformizer extension precisely
when its residue is a square. -/
theorem uniformizer_unit_binary_norm (π : Kˣ) (hπ : v (π:K) = WithZero.exp (-1:ℤ))
    (liftSq : ∀ u : Oˣ, IsSquare (residueUnit v u : κ) → IsSquare (fieldUnit v u : K))
    (u : Oˣ) :
    (∃ x y : K, (fieldUnit v u : K) = x^2-(π:K)*y^2) ↔ IsSquare (residueUnit v u : κ) := by
  constructor
  · rintro ⟨x,y,h⟩
    let z : QuadraticAlgebra K (π:K) 0 := ⟨x,y⟩
    have hz : z.norm = (fieldUnit v u : K) := by rw [h,QuadraticAlgebra.norm_def]; change x*x+0*x*y-(π:K)*y*y=_; ring
    have hxy := (RamifiedQuadratic.integral_iff v hπ z).mp (by
      change v (z.norm) ≤ 1; rw [hz]; exact (u.val).property)
    let a : O := ⟨x,hxy.1⟩
    let b : O := ⟨y,hxy.2⟩
    have lt : v (π:K) < 1 := by rw [hπ,WithZero.exp_lt_one_iff]; decide
    let p : O := ⟨π,lt.le⟩
    have hp : residue O p = 0 := (residue_zero_iff_value_lt_one _ _).mpr lt
    have eq : (u:O) = a^2-p*b^2 := Subtype.ext h
    refine ⟨residue O a,?_⟩
    change residue O (u:O) = _
    rw [eq,map_sub,map_mul,map_pow,hp,zero_mul,sub_zero,pow_two]
  · intro sq
    obtain ⟨t,ht⟩ := liftSq u sq
    exact ⟨t,0,by simpa [pow_two] using ht⟩

end
end Fpt.BrauerReciprocity
