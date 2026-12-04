import Fpt.References.PoonenStoll.ContinuousHTwo

/-! Conjugate choices of a prolongation induce the same localization
on continuous H². The correcting 1-cochain is written explicitly. -/
namespace Fpt.MilneCasselsTate
open Fpt.PoonenStoll.Connecting
noncomputable section
variable {G H V W : Type*}
  [Group G] [TopologicalSpace G] [ContinuousMul G]
  [Group H] [TopologicalSpace H] [ContinuousMul H]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [DistribMulAction H W] [ContinuousSMul H W]

theorem mapHTwo_conjugate (r r' : H →ₜ* G) (f f' : V →+ W) (cf : Continuous f) (cf' : Continuous f')
    (ef : ∀ h d, f (r h • d) = h • f d) (ef' : ∀ h d, f' (r' h • d) = h • f' d)
    (s : G) (conj : ∀ h, s * r h = r' h * s) (coeff : ∀ d, f' (s • d) = f d) :
    mapHTwo r f cf ef = mapHTwo r' f' cf' ef' := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,V) →+ _).range z
  rw [mapHTwo_mk,mapHTwo_mk]
  apply sub_eq_zero.mp
  rw [←map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  let c : C(H,W) := ⟨fun g => f' (u.val (s,r g) - u.val (r' g,s)), cf'.comp
    ((u.val.continuous.comp (continuous_const.prodMk r.continuous)).sub
      (u.val.continuous.comp (r'.continuous.prodMk continuous_const)))⟩
  refine ⟨c,Subtype.ext (ContinuousMap.ext (fun ⟨g,h⟩ => ?_))⟩
  change f' (u.val (s,r g) - u.val (r' g,s)) + g • f' (u.val (s,r h) - u.val (r' h,s)) -
    f' (u.val (s,r (g*h)) - u.val (r' (g*h),s)) = f (u.val (r g,r h)) - f' (u.val (r' g,r' h))
  rw [← coeff, ← ef', ← map_add f', ← map_sub f', ← map_sub f', map_mul, map_mul]
  apply congrArg f'
  rw [smul_sub]
  have e₁ := u.property s (r g) (r h)
  have e₂ := u.property (r' g) s (r h)
  have e₃ := u.property (r' g) (r' h) s
  rw [conj g] at e₁
  rw [conj h] at e₂
  rw [eq_sub_of_add_eq e₁.symm,eq_sub_of_add_eq e₂.symm,eq_sub_of_add_eq e₃.symm]
  abel

end
end Fpt.MilneCasselsTate
