import Fpt.References.PoonenStoll.ChartSpecialization

/-! A chart function has unit value at an integral point whenever its
numerator and denominator are nonzero at the point of the special fibre. -/
namespace Fpt.PoonenStoll
open Polynomial IsLocalRing
noncomputable section
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
local notation "O" => w.valuationSubring

theorem chart_value_unit (A B : O[X]) (x y : O)
    (hn : (A.map (residue O)).eval (residue O x) +
      residue O y * (B.map (residue O)).eval (residue O x) ≠ 0) :
    w ((A.map w.valuationSubring.subtype).eval (x : K) + (y : K) * (B.map w.valuationSubring.subtype).eval (x : K)) = 1 := by
  have hu : IsUnit (A.eval x + y * B.eval x) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_add, map_mul, eval_map_apply] using hn
  have h := (Valuation.integer.integers w).one_of_isUnit hu
  change w (w.valuationSubring.subtype (A.eval x + y * B.eval x)) = 1 at h
  change w ((A.map w.valuationSubring.subtype).eval (w.valuationSubring.subtype x) +
    w.valuationSubring.subtype y * (B.map w.valuationSubring.subtype).eval (w.valuationSubring.subtype x)) = 1
  simpa only [map_add, map_mul, eval_map_apply] using h

theorem chart_fraction_unit (A B C D : O[X]) (x y : O)
    (hn : (A.map (residue O)).eval (residue O x) +
      residue O y * (B.map (residue O)).eval (residue O x) ≠ 0)
    (hd : (C.map (residue O)).eval (residue O x) +
      residue O y * (D.map (residue O)).eval (residue O x) ≠ 0) :
    w (((A.map w.valuationSubring.subtype).eval (x : K) + (y : K) * (B.map w.valuationSubring.subtype).eval (x : K)) /
      ((C.map w.valuationSubring.subtype).eval (x : K) + (y : K) * (D.map w.valuationSubring.subtype).eval (x : K))) = 1 := by
  rw [map_div₀, chart_value_unit w A B x y hn, chart_value_unit w C D x y hd, div_one]

end
end Fpt.PoonenStoll
