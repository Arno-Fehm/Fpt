import Fpt.References.MilneCasselsTate.HTwoConjugacy
import Fpt.References.MilneTate.WeilTwo

/-! A class trivial at a completion evaluates to zero on every subgroup
whose local restriction factors through a conjugate decomposition group. -/
namespace Fpt.MilneCasselsTate
open Fpt.PoonenStoll.Connecting Fpt.MilneTate
noncomputable section
variable {G H J V W : Type*}
  [Group G] [TopologicalSpace G] [ContinuousMul G]
  [Group H] [TopologicalSpace H] [ContinuousMul H]
  [Group J] [TopologicalSpace J] [ContinuousMul J]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DiscreteTopology V]
  [DistribMulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [DiscreteTopology W]
  [DistribMulAction H W] [ContinuousSMul H W]

theorem scalar_pullback_zero_of_local (i : H →ₜ* G) (j : J →ₜ* H) (d : J →ₜ* G)
    (e : V ≃+ W) (eqv : ∀ h v, e (i h • v) = h • e v) (l : V →+ MuTwo)
    (invariant : ∀ h v, l (d h • v) = l v)
    (s : G) (conj : ∀ h, s * d h = i (j h) * s)
    (u : hTwo G V) (loc : mapHTwo i e.toAddMonoidHom continuous_of_discreteTopology eqv u = 0) :
    mapHTwo d l continuous_of_discreteTopology invariant u = 0 := by
  let l' := l.comp (DistribSMul.toAddMonoidHom V s⁻¹)
  have inv' (h : J) (v : V) : l' (i (j h) • v) = l' v := by
    change l (s⁻¹ • (i (j h) • v)) = l (s⁻¹ • v)
    have comm : s⁻¹ * i (j h) = d h * s⁻¹ := by
      calc
        _ = s⁻¹ * (i (j h) * s) * s⁻¹ := by group
        _ = _ := by rw [←conj]; group
    rw [←mul_smul,comm,mul_smul,invariant]
  let q := l'.comp e.symm.toAddMonoidHom
  have eq_q (g : J) (w : W) : q (j g • w) = q w := by
    obtain ⟨v,rfl⟩ := e.surjective w
    change l' (e.symm (j g • e v)) = l' (e.symm (e v))
    rw [← eqv,e.symm_apply_apply,e.symm_apply_apply,inv']
  have hc := DFunLike.congr_fun (mapHTwo_conjugate d (i.comp j) l l' continuous_of_discreteTopology
    continuous_of_discreteTopology invariant inv' s conj (fun v => by
      change l (s⁻¹ • s • v) = l v
      rw [inv_smul_smul])) u
  apply hc.trans
  have hm : mapHTwo (i.comp j) l' continuous_of_discreteTopology inv' u =
      mapHTwo j q continuous_of_discreteTopology eq_q
        (mapHTwo i e.toAddMonoidHom continuous_of_discreteTopology eqv u) := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,V) →+ _).range u
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    exact ContinuousMap.ext fun ⟨g,h⟩ =>
      (congrArg l' (e.symm_apply_apply (a.val (i (j g),i (j h))))).symm
  exact hm.trans (by rw [loc,map_zero])

end
end Fpt.MilneCasselsTate
