import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic

/-! The determinant norm from the canonical quadratic Kummer algebra is
the binary form `x² − a y²`, including when the algebra is split. -/
namespace Fpt.MilneTate
open Polynomial AdjoinRoot
noncomputable section
variable {K : Type*} [Field K]

private abbrev quadraticPolynomial (a : K) := X^2 - C a

/-- Identify the polynomial presentation with the two-coordinate quadratic algebra. -/
def quadraticRootEquiv (a : K) : AdjoinRoot (quadraticPolynomial a) ≃ₐ[K] QuadraticAlgebra K a 0 := by
  let Q := QuadraticAlgebra K a 0
  let A := AdjoinRoot (quadraticPolynomial a)
  let ω : Q := QuadraticAlgebra.omega
  let r : A := root (quadraticPolynomial a)
  have hω : (quadraticPolynomial a).eval₂ (Algebra.ofId K Q) ω = 0 := by
    change (X^2-C a).eval₂ (algebraMap K Q) ω = 0
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, pow_two, eval₂_mul, sub_eq_zero]
    change (QuadraticAlgebra.omega : QuadraticAlgebra K a 0)*QuadraticAlgebra.omega = algebraMap K _ a
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  have hr : r*r = a • (1:A) + (0:K) • r := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one,← pow_two]
    change root (X^2-C a)^2 = algebraMap K (AdjoinRoot (X^2-C a)) a
    rw [AdjoinRoot.algebraMap_eq,root_X_pow_sub_C_pow]
  let f : A →ₐ[K] Q := liftAlgHom _ (Algebra.ofId K Q) ω hω
  let g : Q →ₐ[K] A := QuadraticAlgebra.lift ⟨r,hr⟩
  have hf : f r = ω := liftAlgHom_root _ _ _ _
  have hg : g ω = r := by simp [g,ω,QuadraticAlgebra.lift]
  apply AlgEquiv.ofAlgHom f g
  · exact QuadraticAlgebra.algHom_ext (by change f (g ω) = ω; rw [hg,hf])
  · exact AdjoinRoot.algHom_ext (by change g (f r) = r; rw [hf,hg])

theorem quadratic_norm_formula (a : K) (z : AdjoinRoot (quadraticPolynomial a)) :
    Algebra.norm K z = ((quadraticRootEquiv a z).re)^2 -
      a*((quadraticRootEquiv a z).im)^2 := by
  let q := quadraticRootEquiv a z
  calc
    Algebra.norm K z = Algebra.norm K q := (Algebra.norm_eq_of_algEquiv (quadraticRootEquiv a) z).symm
    _ = q.norm := QuadraticAlgebra.det_toLinearMap_eq_norm q
    _ = _ := by rw [QuadraticAlgebra.norm_def]; ring

theorem quadratic_norm_iff (a b : Kˣ) :
    (∃ z : (AdjoinRoot (quadraticPolynomial (a:K)))ˣ, Algebra.norm K z.val = (b:K)) ↔
      ∃ x y : K, (b:K) = x^2-(a:K)*y^2 := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,_,hz.symm.trans (quadratic_norm_formula _ _)⟩
  · rintro ⟨x,y,h⟩
    let q : QuadraticAlgebra K (a:K) 0 := ⟨x,y⟩
    let e := quadraticRootEquiv (a:K)
    have hn : q.norm = (b:K) := by
      rw [QuadraticAlgebra.norm_def]
      dsimp [q]
      rw [h]
      ring
    have unit : IsUnit q := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hn ▸ b.isUnit)
    let z := Units.map e.symm.toMonoidHom unit.unit
    refine ⟨z,?_⟩
    change Algebra.norm K (e.symm unit.unit.val) = (b:K)
    rw [unit.unit_spec,quadratic_norm_formula]
    change (e (e.symm q)).re ^ 2 - (a:K)*(e (e.symm q)).im^2 = (b:K)
    rw [e.apply_symm_apply]
    exact h.symm

end
end Fpt.MilneTate
