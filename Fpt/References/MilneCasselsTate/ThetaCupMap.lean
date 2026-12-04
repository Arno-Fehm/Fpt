import Fpt.References.MilneTate.CupTwo

/-! Pushing an inhomogeneous cup product through a coefficient map can
be computed before or after passage to continuous second cohomology. -/
namespace Fpt.MilneCasselsTate.Theta
open Fpt.Kummer Fpt.PoonenStoll.Connecting Fpt.MilneTate
noncomputable section
variable {G A B C : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DistribMulAction G B] [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [DistribMulAction G C] [ContinuousSMul G C]

theorem cup_postcompose (e : A →+ A →+ B) (eqv : ∀ (g : G) a b, e (g • a) (g • b) = g • e a b)
    (φ : B →+ C) (hφ : Continuous φ) (equiv : ∀ (g : G) b, φ (g • b) = g • φ b)
    (e' : A →+ A →+ C) (eqv' : ∀ (g : G) a b, e' (g • a) (g • b) = g • e' a b)
    (comm : ∀ a b, e' a b = φ (e a b)) (x y : continuousHOne G A) :
    cup11 e' eqv' x y = mapHTwo (ContinuousMonoidHom.id G) φ hφ equiv (cup11 e eqv x y) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range y
  rw [cup11_mk,cup11_mk]
  change QuotientAddGroup.mk' _ (cupCocycle e' eqv' z t) = QuotientAddGroup.mk' _
    (mapTwoCocycles (ContinuousMonoidHom.id G) φ hφ equiv (cupCocycle e eqv z t))
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  exact comm _ _

theorem twoCup_eq_cup [IsAddKleinFour (torsionTwo A)] (x y : HOneTwo (coboundary G A)) :
    twoCup G A x y = cup11 (weilTwo (torsionTwo A)) (weilTwo_equivariant (G:=G))
      (hOneTwoEquivContinuous G A x) (hOneTwoEquivContinuous G A y) := rfl

end
end Fpt.MilneCasselsTate.Theta
