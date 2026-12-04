import Fpt.Section03.General.Localisation

/-! Equivariant changes of point coordinates preserve continuous H¹
and commute with localization when they commute on points. -/
namespace Fpt.MilneConstant
open Fpt.Kummer
noncomputable section
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G A] [ContinuousSMul G A] [DistribMulAction G B] [ContinuousSMul G B]

def coefficientEquiv (e : A ≃+ B) (acts : ∀ (g : G) x, e (g • x) = g • e x) :
    continuousHOne G A ≃+ continuousHOne G B := by
  let forward := localisation (ContinuousMonoidHom.id G) e.toAddMonoidHom continuous_of_discreteTopology acts
  have invacts (g : G) (x : B) : e.symm (g • x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply,acts,e.apply_symm_apply]
  let back := localisation (ContinuousMonoidHom.id G) e.symm.toAddMonoidHom continuous_of_discreteTopology invacts
  refine { forward.hOne with invFun := back.hOne, left_inv := ?_, right_inv := ?_ }
  · intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    apply congrArg (QuotientAddGroup.mk' (coboundary G A).range)
    exact Subtype.ext (funext fun g => e.symm_apply_apply (z.val g))
  · intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    apply congrArg (QuotientAddGroup.mk' (coboundary G B).range)
    exact Subtype.ext (funext fun g => e.apply_symm_apply (z.val g))

variable {A' B' : Type*} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
  [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
  [DistribMulAction H A'] [ContinuousSMul H A'] [DistribMulAction H B'] [ContinuousSMul H B']

theorem coefficientEquiv_localisation (f : H →ₜ* G) (a : A →+ A') (b : B →+ B')
    (ha : ∀ h x, a (f h • x) = h • a x) (hb : ∀ h x, b (f h • x) = h • b x)
    (e : A ≃+ B) (e' : A' ≃+ B')
    (he : ∀ (g : G) x, e (g • x) = g • e x) (he' : ∀ (h : H) x, e' (h • x) = h • e' x)
    (coords : ∀ x, e' (a x) = b (e x)) (x : continuousHOne G A) :
    coefficientEquiv e' he' ((localisation f a continuous_of_discreteTopology ha).hOne x) =
      (localisation f b continuous_of_discreteTopology hb).hOne (coefficientEquiv e he x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  apply congrArg (QuotientAddGroup.mk' (coboundary H B').range)
  exact Subtype.ext (funext fun h => coords (z.val (f h)))

end
end Fpt.MilneConstant
