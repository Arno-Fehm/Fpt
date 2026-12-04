import Fpt.References.MilneConstant.Frobenius
import Fpt.References.MilneConstant.JacobianTate

/-! Frobenius-equivariant Tate-module maps into the constant elliptic curve. -/
namespace Fpt.MilneConstant
noncomputable section
open Fpt.CharThree AddCommGroup
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3]
variable {J : Type*} [AddCommGroup J]

/-- On the integral Tate module, the square of the `3^h`-power Frobenius is scalar. -/
theorem tateFrobenius_sq (h : ℕ) (t : tateModule 2 (constantModel K).toAffine.Point) :
    tateModule.map (constantFrobenius (K := K) ^ h) (tateModule.map (constantFrobenius (K := K) ^ h) t) =
      (-3 : ℤ) ^ h • t := by
  apply Subtype.ext
  funext n
  change ((constantFrobenius (K := K) ^ h) * (constantFrobenius (K := K) ^ h)) (t.1 n) = (-3 : ℤ) ^ h • (t.1 n)
  rw [← pow_add, ← two_mul, constantFrobenius_even]

/-- The source Frobenius polynomial whose image disappears under every equivariant map. -/
def frobeniusDifference (j : J →+ J) (h : ℕ) : Module.End ℤ_[2] (tateModule 2 J) :=
  (tateModule.map j).comp (tateModule.map j) - ((-3 : ℤ) ^ h) • LinearMap.id

variable (j : J →+ J) (h : ℕ)
variable (f : tateModule 2 J →ₗ[ℤ_[2]] tateModule 2 (constantModel K).toAffine.Point)
variable (commutes : ∀ t, f (tateModule.map j t) = tateModule.map (constantFrobenius (K := K) ^ h) (f t))

include commutes in
theorem range_frobeniusDifference_le_ker : LinearMap.range (frobeniusDifference j h) ≤ f.ker := by
  rintro _ ⟨t, rfl⟩
  change f ((tateModule.map j) ((tateModule.map j) t) - (-3 : ℤ) ^ h • t) = 0
  rw [map_sub, map_zsmul, commutes, commutes, tateFrobenius_sq, sub_self]

include commutes in
/-- The factorisation is integral, including when the source has other Frobenius factors. -/
theorem existsUnique_frobeniusFactor :
    ∃! g : (tateModule 2 J ⧸ LinearMap.range (frobeniusDifference j h)) →ₗ[ℤ_[2]]
        tateModule 2 (constantModel K).toAffine.Point,
      g.comp (LinearMap.range (frobeniusDifference j h)).mkQ = f := by
  let S := LinearMap.range (frobeniusDifference j h)
  have le : S ≤ f.ker := range_frobeniusDifference_le_ker j h f commutes
  refine ⟨S.liftQ f le, S.liftQ_mkQ f le, ?_⟩
  intro g eg
  apply LinearMap.ext
  intro t
  obtain ⟨s, rfl⟩ := S.mkQ_surjective t
  exact DFunLike.congr_fun eg s

end
end Fpt.MilneConstant
