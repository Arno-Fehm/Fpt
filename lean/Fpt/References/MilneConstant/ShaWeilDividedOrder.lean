import Fpt.References.MilneConstant.ShaWeilOrderPullback
import Fpt.References.MilneConstant.ShaKummerDividedPic

/-! Each coefficient of the divisor defining a Weil-coordinate Picard
class is the ramification index times the coefficient on the elliptic curve. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.MilneConstant.ShaExt Fpt.MilneConstant.ShaExt.DivisorClasses
noncomputable section
universe u
variable {κ L : Type u} [Field κ] [IsAlgClosed κ] [Field L] [Algebra κ L]
    (C : Scheme.{u}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
    [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
    [Algebra κ C.functionField] [Algebra L C.functionField] [IsScalarTower κ L C.functionField]
    [Algebra.IsIntegral L C.functionField]

theorem divided_pullback_coefficients
    (constants : algebraMap κ C.functionField = (C ↘ Spec (.of κ)).functionFieldConstants)
    (hL : TauCeti.IsFunctionField κ L) {N : ℕ} (hN : N ≠ 0) (f : Lˣ) (D : TauCeti.Divisor κ L)
    (hf : TauCeti.Divisor.principal hL f = (N:ℤ) • D) :
    ∃ B : C.Divisor, N • B = C.div (Additive.ofMul (Units.map (algebraMap L C.functionField).toMonoidHom f)) ∧
      ∀ P : closedPoints C, ∃ w : AlgebraicCurve.Place κ C.functionField,
        (∀ x : C.functionFieldˣ, w.ord (x:C.functionField) = C.ord (x:C.functionField) P) ∧
        B P = w.ramificationIndex (F:=L) * D.coeff (tauPlace (w.restrict L)) := by
  obtain ⟨B,hB⟩ := (mem_divisibleDivisor C.div N _).mp
    (divisible_pullback_of_principal_multiple C constants hL N f D hf)
  refine ⟨B,hB,fun P => ?_⟩
  obtain ⟨w, hw⟩ := exists_geometric_place_realizing_order C constants P
  refine ⟨w,hw,?_⟩
  have val := congrArg (fun d : C.Divisor => d P) hB
  simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Scheme.div_apply] at val
  rw [← hw] at val
  change (N:ℤ) * B P = w.ord (algebraMap L C.functionField (f:L)) at val
  rw [w.ord_restrict] at val
  have coeff := congrArg (fun d : TauCeti.Divisor κ L => d.coeff (tauPlace (w.restrict L))) hf
  simp only [TauCeti.Divisor.coeff_principal, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul] at coeff
  change (w.restrict L).ord (f:L) = (N:ℤ) * _ at coeff
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN) (val.trans (by rw [coeff]; ring))

end
end Fpt.MilneConstant.ShaTate
