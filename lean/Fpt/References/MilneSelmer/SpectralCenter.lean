import Fpt.Section03.General.AbsoluteInertia
import Fpt.Section03.General.PlaceRestriction

/-! The valuation of the local separable closure restricts to the finite
prime of the global rational function field. We use its real-valued
spectral normalization to compare different finite local subfields. -/
namespace Fpt.MilneSelmer
noncomputable section
open Fpt.CompletedPlace NNReal Polynomial IsUltrametricDist
set_option maxHeartbeats 1400000
private def spectralValuation (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    Valuation L ℝ≥0 := by
  let := spectralNorm.nontriviallyNormedField K L
  let : IsUltrametricDist L :=
    isUltrametricDist_iff_isNonarchimedean_norm.mpr (isNonarchimedean_spectralNorm (K:=K) (L:=L))
  exact NormedField.valuation

private theorem spectralValuation_coe (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (x : L) : (spectralValuation K L x : ℝ) = spectralNorm K L x := rfl

variable {k : Type} [Field k] (ν : FinitePlace k)
local notation "P" => (some ν : Place k)
local notation "Kv" => FieldAt P
local notation "T" => SeparableClosure Kv

/-- The spectral valuation on the whole separable closure. -/
def localAbsoluteVal : Valuation T ℝ≥0 := by
  let v : Valuation Kv Γ := Valued.v
  let : v.IsNontrivial := valuation_nontrivial P
  let : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  let := Valued.toNontriviallyNormedField Kv Γ
  exact spectralValuation Kv T

theorem localAbsoluteVal_spectral (t : T) : (localAbsoluteVal ν t : ℝ) = placeSpectral P T t := by
  let v : Valuation Kv Γ := Valued.v
  let : v.IsNontrivial := valuation_nontrivial P
  let : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  let := Valued.toNontriviallyNormedField Kv Γ
  exact spectralValuation_coe Kv T t

variable [Finite k]
/-- The spectral valuation gives the same integral elements and units
on the local base field as its normalized discrete valuation. -/
theorem localAbsoluteVal_extends (a : Kv) :
    (localAbsoluteVal ν (algebraMap Kv T a) ≤ 1 ↔ Valued.v a ≤ 1) ∧
    (localAbsoluteVal ν (algebraMap Kv T a) = 1 ↔ Valued.v a = 1) := by
  let M : FiniteGaloisIntermediateField Kv T := ⊥
  have e : localAbsoluteVal ν (algebraMap Kv T a) = levelVal ν M (algebraMap Kv M a) := by
    apply NNReal.eq
    rw [localAbsoluteVal_spectral]
    exact (placeSpectral_map P M.toIntermediateField.val (algebraMap Kv M a)).trans
      ((finite_extension_spectral ν M).choose_spec.2.2.2.2 _).symm
  rw [e]
  exact level_extends ν M a

/-- Under every embedding compatible with completion, the center of the
spectral valuation on the polynomial ring is the original finite prime. -/
theorem spectral_center_base {j : SeparableClosure (RatFunc k) →+* T}
    (agrees : ∀ a : RatFunc k, j (algebraMap _ _ a) = algebraMap Kv T (inclusion P a)) (f : k[X]) :
    (localAbsoluteVal ν (j (algebraMap _ _ (algebraMap k[X] (RatFunc k) f))) ≤ 1) ∧
    (localAbsoluteVal ν (j (algebraMap _ _ (algebraMap k[X] (RatFunc k) f))) < 1 ↔ f ∈ ν.asIdeal) := by
  rw [agrees]
  have e := localAbsoluteVal_extends ν (polynomialMap P f)
  refine ⟨e.1.mpr (integralMap ν f).property, ?_⟩
  exact (lt_iff_le_and_ne.trans ((and_congr e.1 (not_congr e.2)).trans lt_iff_le_and_ne.symm)).trans
    ((value_poly_small ν f).trans Ideal.Quotient.eq_zero_iff_mem)

end
end Fpt.MilneSelmer
