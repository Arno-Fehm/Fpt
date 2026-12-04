import Fpt.References.PoonenStoll.ContinuousHTwo

/-! The continuous cup product in bidegree (1,1), using the project's
inhomogeneous complexes in both degrees. The two cochains in the proof
of descent give explicit coboundaries when either input is principal. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.PoonenStoll.Connecting
noncomputable section

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [DistribMulAction G C] [ContinuousSMul G C]
  (b : A →+ B →+ C) (equivariance : ∀ (g : G) a t, b (g • a) (g • t) = g • b a t)

include b equivariance

/-- In inhomogeneous coordinates the cup is `b(z(g),g t(h))`. -/
def cupCocycle (z : cocycles G A) (t : cocycles G B) : twoCocycles G C :=
  ⟨⟨fun p => b (z.val p.1) (p.1 • t.val p.2),
    (continuous_of_discreteTopology (f := fun q : A × B => b q.1 q.2)).comp
      ((z.property.1.comp continuous_fst).prodMk (continuous_fst.smul (t.property.1.comp continuous_snd)))⟩, by
    intro g h k
    change b (z.val g) (g • t.val h) + b (z.val (g*h)) ((g*h) • t.val k) =
      g • b (z.val h) (h • t.val k) + b (z.val g) (g • t.val (h*k))
    rw [z.property.2, t.property.2, smul_add, map_add, AddMonoidHom.add_apply, map_add,
      mul_smul, equivariance]
    abel⟩

private theorem left_boundary (a : A) (t : cocycles G B) :
    cupCocycle b equivariance (coboundary G A a) t ∈
      (differential : C(G,C) →+ twoCocycles G C).range := by
  refine ⟨⟨fun g => b a (t.val g), (continuous_of_discreteTopology (f := b a)).comp t.property.1⟩, ?_⟩
  apply Subtype.ext
  apply ContinuousMap.ext
  rintro ⟨g,h⟩
  change b a (t.val g) + g • b a (t.val h) - b a (t.val (g*h)) =
    b (g • a - a) (g • t.val h)
  rw [t.property.2, map_add, map_sub, AddMonoidHom.sub_apply, equivariance]
  abel

private theorem right_boundary (z : cocycles G A) (t : B) :
    cupCocycle b equivariance z (coboundary G B t) ∈
      (differential : C(G,C) →+ twoCocycles G C).range := by
  refine ⟨⟨fun g => -b (z.val g) (g • t),
    ((continuous_of_discreteTopology (f := fun q : A × B => b q.1 q.2)).comp
      (z.property.1.prodMk (continuous_id.smul continuous_const))).neg⟩, ?_⟩
  apply Subtype.ext
  apply ContinuousMap.ext
  rintro ⟨g,h⟩
  change -b (z.val g) (g • t) + g • -b (z.val h) (h • t) - -b (z.val (g*h)) ((g*h) • t) =
    b (z.val g) (g • (h • t - t))
  rw [z.property.2, map_add, AddMonoidHom.add_apply, mul_smul, equivariance, smul_neg,
    smul_sub, map_sub]
  abel

private def cupCocyclesRight (z : cocycles G A) : cocycles G B →+ twoCocycles G C where
  toFun t := cupCocycle b equivariance z t
  map_zero' := by
    apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
    change b (z.val g) (g • (0 : B)) = 0
    rw [smul_zero,map_zero]
  map_add' x y := by
    apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
    change b (z.val g) (g • (x.val h + y.val h)) = _
    rw [smul_add,map_add]; rfl

private def cupRight (z : cocycles G A) : continuousHOne G B →+ hTwo G C :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (cupCocyclesRight b equivariance z)) (by
    rintro _ ⟨t,rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr (right_boundary b equivariance z t))

private def cupLeft : cocycles G A →+ (continuousHOne G B →+ hTwo G C) where
  toFun := cupRight b equivariance
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G B).range x
    change QuotientAddGroup.mk' _ (cupCocycle b equivariance 0 t) = 0
    rw [← map_zero (QuotientAddGroup.mk' _)]
    apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
    change b 0 (g • t.val h) = 0; rw [map_zero]; rfl
  map_add' z w := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G B).range x
    change QuotientAddGroup.mk' _ (cupCocycle b equivariance (z+w) t) =
      QuotientAddGroup.mk' _ (cupCocycle b equivariance z t) + QuotientAddGroup.mk' _ (cupCocycle b equivariance w t)
    rw [← map_add]
    apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
    change b (z.val g + w.val g) (g • t.val h) = _
    rw [map_add]; rfl

/-- The continuous bilinear cup product of two degree-one classes. -/
def cup11 : continuousHOne G A →+ continuousHOne G B →+ hTwo G C :=
  QuotientAddGroup.lift _ (cupLeft b equivariance) (by
    rintro _ ⟨a,rfl⟩
    apply AddMonoidHom.ext
    intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G B).range x
    exact (QuotientAddGroup.eq_zero_iff _).mpr (left_boundary b equivariance a t))

@[simp] theorem cup11_mk (z : cocycles G A) (t : cocycles G B) :
    cup11 b equivariance (QuotientAddGroup.mk' _ z) (QuotientAddGroup.mk' _ t) =
      QuotientAddGroup.mk' _ (cupCocycle b equivariance z t) := rfl

end
end Fpt.MilneTate
