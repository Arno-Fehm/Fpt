import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import Fpt.Section03.CharThree.LocalQuotient

/-! Over a sufficiently large residue field, translating any particular
torsor point by local elliptic points avoids a prescribed finite set
of geometric residue points. -/
namespace Fpt.PoonenStoll
open WeierstrassCurve
noncomputable section
attribute [local instance] Classical.decEq

/-- A uniform lower bound for all elliptic curves over the residue field. -/
theorem more_points_than {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic]
    (N : ℕ) (large : 4*(N+1) ≤ Nat.card k) : N < Nat.card W.toAffine.Point := by
  have h := W.hasse_bound
  have hq : (4:ℤ)*(N+1) ≤ Nat.card k := by exact_mod_cast large
  by_contra! hsmall
  have hn : (Nat.card W.toAffine.Point : ℤ) ≤ N := by exact_mod_cast hsmall
  have hn0 : (0:ℤ) ≤ N := Nat.cast_nonneg _
  nlinarith [sq_nonneg ((Nat.card k : ℤ)+1-Nat.card W.toAffine.Point-4)]

/-- A translate of the reduction of a rational point can avoid any
exceptional set smaller than the elliptic group over the residue field. -/
theorem exists_translate_avoiding {A E B : Type*} [Finite E] [AddGroup B]
    (red : A → E) (surj : Function.Surjective red) (embed : E → B) (inj : Function.Injective embed)
    (P : B) (bad : Finset B) (room : bad.card < Nat.card E) : ∃ R, P + embed (red R) ∉ bad := by
  by_contra! h
  let g (Q : E) : ↥bad := ⟨P + embed Q,by
    obtain ⟨R,rfl⟩ := surj Q
    exact h R⟩
  have hcard := Nat.card_le_card_of_injective g (fun x y eq => inj (add_left_cancel (congrArg Subtype.val eq)))
  have size : Nat.card ↥bad = bad.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (not_le_of_gt room) (hcard.trans_eq size)

variable {K Γ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) (W : WeierstrassCurve.Affine K)
  [WeierstrassCurve.IsIntegral v.valuationSubring W]
  [(WeierstrassCurve.integralModel v.valuationSubring W).IsElliptic]
  [HenselianLocalRing v.valuationSubring] [Finite (IsLocalRing.ResidueField v.valuationSubring)]
abbrev residueModel :=
  (WeierstrassCurve.integralModel v.valuationSubring W).map (IsLocalRing.residue v.valuationSubring)

theorem exists_local_translate_avoiding {B : Type*} [AddGroup B]
    (embed : (residueModel v W).toAffine.Point → B) (inj : Function.Injective embed)
    (P : B) (bad : Finset B) (large : 4*(bad.card+1) ≤ Nat.card (IsLocalRing.ResidueField v.valuationSubring)) :
    ∃ R : W.Point, P + embed (WeierstrassCurve.Affine.Point.reductionHom v R) ∉ bad := by
  letI := Fpt.CharThree.finite_points_over_finite_field (residueModel v W)
  exact exists_translate_avoiding _ (WeierstrassCurve.Affine.Point.reductionHom_surjective v (W:=W))
    embed inj P bad (more_points_than (residueModel v W) bad.card large)

end
end Fpt.PoonenStoll
