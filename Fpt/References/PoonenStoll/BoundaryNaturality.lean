import Fpt.References.PoonenStoll.ContinuousHTwo

/-! Restriction and change of coefficients for the Picard connecting class.
These operations enter when passing from divisors supported on separable points
to all geometric divisors, or when restricting a torsor to a completion. -/

namespace Fpt.PoonenStoll.Connecting
open Fpt.Kummer
noncomputable section

variable {G H D E A B : Type*}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D] [DistribMulAction G D]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [DistribMulAction H E]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DistribMulAction H B]

/-- A restriction of the acting group with commuting maps on divisors and
divisor classes. -/
structure PresentationMap (G H : Type*) {D E A B : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup D] [TopologicalSpace D] [DistribMulAction G D]
    [AddCommGroup E] [TopologicalSpace E] [DistribMulAction H E]
    [AddCommGroup A] [TopologicalSpace A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DistribMulAction H B]
    (π : D →+ A) (ρ : E →+ B) where
  group : H →* G
  group_continuous : Continuous group
  divisors : D →+ E
  divisors_continuous : Continuous divisors
  divisors_equivariant : ∀ (h : H) (d : D), divisors (group h • d) = h • divisors d
  classes : A →+ B
  classes_continuous : Continuous classes
  classes_equivariant : ∀ (h : H) (a : A), classes (group h • a) = h • classes a
  commutes : ∀ d, ρ (divisors d) = classes (π d)

namespace PresentationMap
variable {π : D →+ A} {ρ : E →+ B} (m : PresentationMap G H π ρ)

/-- Apply the restriction and the coefficient map to a continuous cocycle of divisor classes. -/
def onCocycles : cocycles G A →+ cocycles H B where
  toFun z := ⟨fun h => m.classes (z.val (m.group h)),
    m.classes_continuous.comp (z.property.1.comp m.group_continuous), by
      intro g h
      change m.classes (z.val (m.group (g*h))) = m.classes (z.val (m.group g)) +
        g • m.classes (z.val (m.group h))
      rw [map_mul, z.property.2, map_add, m.classes_equivariant]⟩
  map_zero' := Subtype.ext (funext fun _ => m.classes.map_zero)
  map_add' z z' := Subtype.ext (funext fun _ => m.classes.map_add _ _)

variable [ContinuousSMul G A] [ContinuousSMul H B]

/-- Restriction in continuous H¹ with the indicated coefficient map. -/
def onHOne : continuousHOne G A →+ continuousHOne H B :=
  QuotientAddGroup.map _ _ m.onCocycles (by
    rintro z ⟨a,rfl⟩
    refine ⟨m.classes a, Subtype.ext (funext fun h => ?_)⟩
    change h • m.classes a - m.classes a = m.classes (m.group h • a - a)
    rw [map_sub, m.classes_equivariant])

private def restriction : H →ₜ* G := ⟨m.group, m.group_continuous⟩

private abbrev onOneCochains := mapOneCochains m.restriction m.divisors m.divisors_continuous

/-- Apply the restriction to both Galois arguments of a kernel-valued 2-cocycle. -/
def onKernelTwo : kernelTwo G π →+ kernelTwo H ρ :=
  ((mapTwoCocycles m.restriction m.divisors m.divisors_continuous
    m.divisors_equivariant).comp (kernelTwo G π).subtype).codRestrict _ (by
    intro u g h
    change ρ (m.divisors (u.val.val (m.group g,m.group h))) = 0
    rw [m.commutes, u.property, map_zero])

variable [ContinuousMul G] [ContinuousMul H] [ContinuousSMul G D] [ContinuousSMul H E]
  (eπ : ∀ (g : G) (d : D), π (g • d) = g • π d)
  (eρ : ∀ (h : H) (e : E), ρ (h • e) = h • ρ e)

omit [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] [ContinuousSMul G A] [ContinuousSMul H B] in
private theorem commutes_differential (f : C(G,D)) (g h : H) :
    (differential (m.onOneCochains f)).val (g,h) =
      m.divisors ((differential f).val (m.group g,m.group h)) :=
  (congrArg (fun u : twoCocycles H E => u.val (g,h)) (mapTwoCocycles_differential
    m.restriction m.divisors m.divisors_continuous m.divisors_equivariant f)).symm

/-- The induced map on continuous H² of the kernels of the two presentations. -/
def onKernelHTwo : kernelHTwo π eπ →+ kernelHTwo ρ eρ :=
  QuotientAddGroup.map _ _ m.onKernelTwo (by
    rintro u ⟨f,rfl⟩
    let k : kernelOne H ρ := ⟨m.onOneCochains f.val, fun h => by
      change ρ (m.divisors (f.val (m.group h))) = 0
      rw [m.commutes, f.property, map_zero]⟩
    exact ⟨k, Subtype.ext (Subtype.ext (ContinuousMap.ext fun ⟨g,h⟩ =>
      m.commutes_differential f.val g h))⟩)

variable [DiscreteTopology A] [DiscreteTopology B]

/-- Naturality of the Picard connecting homomorphism, including change of group. -/
theorem connecting_natural (ontoπ : Function.Surjective π) (ontoρ : Function.Surjective ρ)
    (x : continuousHOne G A) :
    m.onKernelHTwo eπ eρ (connecting π eπ ontoπ x) =
      connecting ρ eρ ontoρ (m.onHOne x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range x
  let f : C(G,D) := ⟨fun g => (ontoπ (z.val g)).choose,
    (continuous_of_discreteTopology (f := fun a : A => (ontoπ a).choose)).comp z.property.1⟩
  have hf (g : G) : π (f g) = z.val g := (ontoπ (z.val g)).choose_spec
  have hk (h : H) : ρ (m.onOneCochains f h) = (m.onCocycles z).val h := by
    change ρ (m.divisors (f (m.group h))) = m.classes (z.val (m.group h))
    rw [m.commutes, hf]
  change m.onKernelHTwo eπ eρ (connectingCocycles π eπ ontoπ z) =
    connectingCocycles ρ eρ ontoρ (m.onCocycles z)
  rw [connectingCocycles_eq π eπ ontoπ z f hf,
    connectingCocycles_eq ρ eρ ontoρ _ _ hk]
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (Subtype.ext (ContinuousMap.ext fun ⟨g,h⟩ =>
    (m.commutes_differential f g h).symm))

end PresentationMap
end
end Fpt.PoonenStoll.Connecting
