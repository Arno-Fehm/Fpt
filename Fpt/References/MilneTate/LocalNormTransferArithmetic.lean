import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Tactic

/-! In characteristic three, every quadratic field extension has a nonsquare norm.
In odd degrees at most three this already follows from the norm of a base element. -/
namespace Fpt.MilneTate

variable (K L : Type*) [Field K] [CharP K 3] [Field L] [Algebra K L] [FiniteDimensional K L]

private theorem quadratic_exists_nonsquare_norm (h : Module.finrank K L = 2) :
    ∃ z : L, ¬ IsSquare (Algebra.norm K z) := by
  let : Algebra.IsQuadraticExtension K L := { finrank_eq_two' := h }
  obtain ⟨A,B,⟨e⟩⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := K) (A := L)
  let Q := QuadraticAlgebra K A B
  let c : Q := ⟨B,1⟩
  let d := B^2+A
  have three : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hc : c^2 = algebraMap K Q d := by
    rw [pow_two]
    apply QuadraticAlgebra.ext
    · change B*B+A*1*1=B^2+A
      ring
    · change B*1+1*B+B*1*1=0
      linear_combination B*three
  have hd : ¬ IsSquare d := by
    rintro ⟨r,hr⟩
    have he : (e.symm c)^2 = (algebraMap K L r)^2 := by
      apply e.injective
      rw [map_pow, map_pow, e.apply_symm_apply, e.commutes, hc, ← map_pow]
      simp [hr,pow_two,Q]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h₁ | h₂
    · have h' := congrArg (fun z : L => (e z).im) h₁
      simp [c] at h'
    · have h' := congrArg (fun z : L => (e z).im) h₂
      simp [c] at h'
  have norm (s : K) : Algebra.norm K (e.symm (⟨s+B,1⟩ : Q)) = s^2-d := by
    let q : Q := ⟨s+B,1⟩
    calc
      _ = Algebra.norm K q := by rw [← Algebra.norm_eq_of_algEquiv e (e.symm q), e.apply_symm_apply]
      _ = q.norm := QuadraticAlgebra.det_toLinearMap_eq_norm q
      _ = _ := by
        change (s+B)*(s+B)+B*(s+B)*1-A*1*1=s^2-(B^2+A)
        linear_combination (s*B+B^2)*three
  by_cases hn : IsSquare (-d)
  · obtain ⟨s,hs⟩ := hn
    refine ⟨e.symm (⟨s+B,1⟩ : Q), ?_⟩
    rw [norm, show s^2-d=d by rw [show s^2= -d by simpa [pow_two] using hs.symm]; linear_combination -d*three]
    exact hd
  · refine ⟨e.symm (⟨0+B,1⟩ : Q), ?_⟩
    rw [norm]
    simpa using hn

/-- In degree at most three the norm image contains a nonsquare whenever the
base field contains a nonsquare. No ramification or separability hypothesis is needed. -/
theorem exists_nonsquare_norm_of_finrank_le_three (h : Module.finrank K L ≤ 3)
    (hn : ∃ a : K, ¬ IsSquare a) : ∃ z : L, ¬ IsSquare (Algebra.norm K z) := by
  have hp := Module.finrank_pos (R := K) (M := L)
  have cases : Module.finrank K L = 1 ∨ Module.finrank K L = 2 ∨ Module.finrank K L = 3 := by omega
  obtain ⟨a,ha⟩ := hn
  rcases cases with h₁ | h₂ | h₃
  · exact ⟨algebraMap K L a, by simpa [Algebra.norm_algebraMap,h₁] using ha⟩
  · exact quadratic_exists_nonsquare_norm K L h₂
  · refine ⟨algebraMap K L a, ?_⟩
    rw [Algebra.norm_algebraMap,h₃]
    rintro ⟨r,hr⟩
    have ha₀ : a ≠ 0 := fun h₀ => ha (by rw [h₀]; exact ⟨0, by simp⟩)
    apply ha
    refine ⟨r/a, ?_⟩
    field_simp
    linear_combination hr

end Fpt.MilneTate
