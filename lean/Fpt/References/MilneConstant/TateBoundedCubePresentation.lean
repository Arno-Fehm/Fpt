import Fpt.References.MilneConstant.TateAbelianCubeSections
import Fpt.References.MilneConstant.TateSymmetricEffectivity
import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationIso

/-! Projective presentations in uniformly bounded powers of ample abelian line bundles. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj Scheme Scheme.Modules

universe u

/-- A symmetric ample module on a geometric abelian variety in characteristic three has a
projective presentation in a positive power bounded by three times one more than its dimension. -/
theorem exists_bounded_projPresentation_symmetric_ample_char_three {k : Type u}
    [Field k] [CharP k 3] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
    [GrpObj (Over.mk t)] [IsAbelianVariety (Over.mk t)]
    (L : X.Modules) (hL : IsAmple t L) (hsymm : Nonempty (overPullback ι[Over.mk t] L ≅ L)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ (IsAbelianVariety.dim (Over.mk t) + 1) * 3 ∧
      ∃ N : ℕ, Nonempty ((L.tensorPow m).ProjPresentation t N) := by
  have : L.IsInvertible := hL.isInvertible
  obtain ⟨n, hn, hd, s, hs⟩ :=
    exists_symmetric_ample_effective_pow_char_three (Over.mk t) L hL hsymm
  obtain ⟨N, ⟨P⟩⟩ := exists_projPresentation_abelian_cube t (L.tensorPow n) s hs
  let e := nyllTensorPowIsoTensorPow (L.tensorPow n) 3 ≪≫ (L.tensorPowMulIso n 3).symm
  obtain ⟨P', -, -⟩ := P.exists_of_iso e
  exact ⟨n * 3, by positivity, Nat.mul_le_mul_right 3 hd, N, ⟨P'⟩⟩

end Fpt.MilneConstant
