import Fpt.References.MilneTate.CupElliptic
import Fpt.References.MilneTate.CupInvariant

/-! The invariant quadratic refinement that is one on each of the three
nonzero points makes the two-Weil cup alternating on all of H¹. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.PoonenStoll.Connecting Fpt.EllipticGalois Fpt.MilneLocalEuler
noncomputable section

private def qbit {V : Type*} [Zero V] [DecidableEq V] (x : V) : ZMod 2 := if x = 0 then 0 else 1

private theorem qbit_map {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [DecidableEq V] [DecidableEq W] (e : V ≃+ W) (x : V) : qbit (e x) = qbit x := by
  simp only [qbit, map_eq_zero_iff e e.injective]

private theorem qbit_plane : ∀ x y : ZMod 2 × ZMod 2,
    qbit x + qbit y - qbit (x+y) = if x=0 ∨ y=0 ∨ x=y then 0 else 1 := by decide

variable {V G : Type*} [AddCommGroup V] [IsAddKleinFour V]

private theorem qbit_polar [DecidableEq V] (x y : V) : qbit x + qbit y - qbit (x+y) = weilTwo V x y := by
  obtain ⟨e⟩ := IsAddKleinFour.nonempty_addEquiv (G₁ := V) (G₂ := ZMod 2 × ZMod 2)
  have h := qbit_plane (e x) (e y)
  rw [← map_add] at h
  simp only [qbit_map,map_eq_zero_iff e e.injective,e.injective.eq_iff] at h
  rw [weilTwo_apply]
  split <;> rename_i hh <;> simpa only [hh, if_true, if_false] using h

variable [Group G] [TopologicalSpace G] [ContinuousMul G]
  [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
  [DistribMulAction G V] [ContinuousSMul G V]

theorem weilCup_alternating (x : continuousHOne G V) :
    cup11 (weilTwo V) (weilTwo_equivariant (G := G)) x x = 0 := by
  classical
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G V).range x
  rw [cup11_mk]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨⟨fun g => qbit (z.val g), (continuous_of_discreteTopology (f := fun x : V => (qbit x : MuTwo))).comp
    z.property.1⟩, ?_⟩
  apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  change qbit (z.val g) + qbit (z.val h) - qbit (z.val (g*h)) = weilTwo V (z.val g) (g • z.val h)
  have inv : qbit (g • z.val h) = qbit (z.val h) := qbit_map (DistribMulAction.toAddEquiv V g) (z.val h)
  rw [z.property.2, ← qbit_polar, inv]

variable {K : Type} [Field K] [CharP K 3]
attribute [local instance] Classical.decEq

theorem ellipticCup_alternating (E : WeierstrassCurve K) (x : HOneTwo (geometricCoboundary E)) :
    ellipticCup E x x = 0 := by
  classical
  by_cases h : E.IsElliptic
  · let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
    simp only [ellipticCup, dif_pos h]
    exact weilCup_alternating ((hOneTwoEquivContinuous Gal(SeparableClosure K/K) (Points E (SeparableClosure K))) x)
  · simp [ellipticCup,h]

theorem ellipticCup_symmetric (E : WeierstrassCurve K) (x y : HOneTwo (geometricCoboundary E)) :
    ellipticCup E x y = ellipticCup E y x := by
  have h := ellipticCup_alternating E (x+y)
  simp only [map_add,AddMonoidHom.add_apply,ellipticCup_alternating,zero_add,add_zero] at h
  have zero := two_smul_sign_class (ellipticCup E y x)
  rw [two_nsmul] at zero
  exact add_left_cancel (h.trans zero.symm)

end
end Fpt.MilneTate
