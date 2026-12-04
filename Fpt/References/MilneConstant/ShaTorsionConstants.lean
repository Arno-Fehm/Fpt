import Fpt.References.MilneConstant.FrobeniusGalois
import Fpt.Section03.General.EllipticGalois
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantExtension

/-! The geometric Galois group acts trivially on every level of the constant curve's
2-adic Tate module. We prove that its torsion coordinates already lie in finite fields. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.EllipticReduction WeierstrassCurve.Affine Polynomial
attribute [local instance] Classical.decEq

private theorem scalar_congruence (n : ℕ) :
    ∃ c : ℤ, (-3 : ℤ)^(2^n) = 1 + (2 : ℤ)^(n+2)*c := by
  induction n with
  | zero => exact ⟨-1, by norm_num⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (2 : ℤ)^(n+1)*c^2, ?_⟩
    rw [pow_succ (2 : ℕ) n, pow_mul, hc]
    simp only [pow_succ]
    ring

variable {k E S : Type} [Field k] [Field E] [Field S]

theorem torsion_frobenius_period [CharP S 3] (n : ℕ) (P : (constantModel S).toAffine.Point)
    (tors : (2 : ℤ)^n • P = 0) : (constantFrobenius ^ (2*2^n)) P = P := by
  obtain ⟨c, hc⟩ := scalar_congruence n
  rw [constantFrobenius_even, hc, add_zsmul, one_zsmul,
    show (2:ℤ)^(n+2)*c = (4*c)*(2:ℤ)^n by rw [pow_add]; ring,
    mul_smul, tors, smul_zero, add_zero]

variable (k) [Algebra k S] [CharP k 3]

private theorem coordinate_separable (m : ℕ) (hm : m ≠ 0) (x : S) (hx : x^(3^m) = x) :
    x ∈ separableClosure k S := by
  apply mem_separableClosure_iff.mpr
  apply (galois_poly_separable (K := k) 3 (3^m) (dvd_pow_self _ hm)).of_dvd
  apply minpoly.dvd
  simp [hx]

theorem torsion_coordinates_mem_constants [CharP S 3] (n : ℕ) {x y : S}
    (h : (constantModel S).toAffine.Nonsingular x y)
    (tors : (2 : ℤ)^n • (Point.some x y h) = 0) :
    x ∈ separableClosure k S ∧ y ∈ separableClosure k S := by
  have periodic := torsion_frobenius_period n _ tors
  obtain ⟨_, e⟩ := constantFrobenius_pow_some (2*2^n) h
  rw [e, Point.some.injEq] at periodic
  exact ⟨coordinate_separable k _ (by positivity) x periodic.1,
    coordinate_separable k _ (by positivity) y periodic.2⟩

variable [Algebra E S] [CharP S 3]

/-- Every automorphism over the compositum with the algebraic constants fixes every
power-of-two torsion point, for the coordinate Galois action used in arithmetic cohomology. -/
theorem geometricSubgroup_fixes_torsion [dS : DecidableEq S]
    (σ : (FunctionField.geometricConstantExtension k E S).fixingSubgroup)
    (n : ℕ) (P : Points (constantModel E) S) (tors : (2 : ℤ)^n • P = 0) :
    σ.1 • P = P := by
  have dEq : dS = Classical.decEq S := Subsingleton.elim _ _
  subst dS
  cases P with
  | zero => exact smul_zero _
  | some x y h =>
    have eqModel : (constantModel E).baseChange S = constantModel S := by
      simp [WeierstrassCurve.baseChange, constantModel, shortModel_map]
    have ht := congrArg (pointCongr eqModel) tors
    change (pointCongr eqModel) ((2 : ℤ)^n • (Point.some x y h)) = (pointCongr eqModel) 0 at ht
    rw [map_zsmul, map_zero, pointCongr_some] at ht
    obtain ⟨hx, hy⟩ := torsion_coordinates_mem_constants k n _ ht
    have fix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp σ.2
    change Point.some (σ.1 x) (σ.1 y) _ = Point.some x y h
    exact Point.some.injEq .. |>.mpr
      ⟨fix x (IntermediateField.subset_adjoin _ _ hx), fix y (IntermediateField.subset_adjoin _ _ hy)⟩

end
end Fpt.MilneConstant.ShaTate
