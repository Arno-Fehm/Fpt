import Fpt.Section03.General.LocalExtensions
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! Normalization of the intrinsic DVR valuation on the completed local
field. Its valuation agrees, including at zero, with the extension of the
original closed-place valuation. -/

namespace Fpt.CompletedPlace
noncomputable section
variable {k : Type} [Field k]

theorem dvr_valuation_eq (P : Place k) (x : FieldAt P) :
    (IsDiscreteValuationRing.maximalIdeal (integers (FieldAt P))).valuation (FieldAt P) x=Valued.v x := by
  let K := FieldAt P
  let v : Valuation K Γ := Valued.v
  let O := v.integer
  let ν := IsDiscreteValuationRing.maximalIdeal O
  let w := ν.valuation K
  obtain ⟨s,hs⟩ := uniformizer P
  have hs' : v s=WithZero.exp (-1 : ℤ) := hs
  have hlt : v s<1 := by rw [hs',WithZero.exp_lt_one_iff]; decide
  have hs₀ : s≠0 := by intro e; rw [e,map_zero] at hs'; exact WithZero.exp_ne_zero hs'.symm
  let π : O := ⟨s,hlt.le⟩
  have hm : IsLocalRing.maximalIdeal O=Ideal.span {π} := by
    ext a
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,Valuation.Integer.not_isUnit_iff_valuation_lt_one,
      Ideal.mem_span_singleton,(Valuation.integer.integers v).dvd_iff_le]
    change v (a:K)<1 ↔ v (a:K)≤v s
    rw [hs']
    by_cases hz : v (a:K)=0
    · simp [hz]
    · rw [←WithZero.exp_log hz,WithZero.exp_lt_one_iff,WithZero.exp_le_exp]
      omega
  have hp : Irreducible π := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π
    (by intro e; exact hs₀ (congrArg Subtype.val e)) hm
  have hwp : w (algebraMap O K π)=WithZero.exp (-1 : ℤ) :=
    (ν.valuation_of_algebraMap π).trans (ν.intValuation_singleton hp.ne_zero hm)
  by_cases hx : x=0
  · simp [hx]
  obtain ⟨n,u,he⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp hx
  have hwu : w (algebraMap O K (u:O))=1 :=
    ν.valuation_eq_one_iff_notMem.mpr (by
      change (u:O)∉IsLocalRing.maximalIdeal O
      simp [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff])
  have hvu : v (algebraMap O K (u:O))=1 :=
    (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mp u.isUnit
  have hvs : v (algebraMap O K π) = WithZero.exp (-1:ℤ) := hs
  change w x=v x
  rw [he,Units.smul_def,Algebra.smul_def,map_mul,map_mul,map_zpow₀,map_zpow₀,hwp,hwu,hvu,hvs]

end
end Fpt.CompletedPlace
