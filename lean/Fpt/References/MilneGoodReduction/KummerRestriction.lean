import Fpt.References.MilneGoodReduction.InertiaHalves
import Fpt.Section03.General.EllipticLocalisation
import Fpt.Section03.General.TransportInertia

/-! The restriction to inertia of the Kummer class of a local point vanishes
at good reduction. Its representing cocycle is the coboundary of a half of
the point. All such halves are fixed by inertia, so restriction even makes
this representative zero. -/

namespace Fpt.MilneGoodReduction
open Fpt.Kummer Fpt.CompletedPlace Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq

section Cohomology
variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]

/-- In a Galois module, the Kummer image restricts trivially to every
subgroup that fixes all halves of invariant elements. -/
theorem trivialOn_of_fixed_halves (I : Subgroup G)
    (fixes : ∀ (Q : A), (∀ g : G, g • (2 • Q) = 2 • Q) → ∀ g : I, g.val • Q = Q)
    (x : HOneTwo (coboundary G A)) (hx : x ∈ (forget (coboundary G A)).ker) : TrivialOn I x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change forget (coboundary G A) (QuotientAddGroup.mk' _ z) = 0 at hx
  rw [forget_mk] at hx
  obtain ⟨Q,hQ⟩ := (QuotientAddGroup.eq_zero_iff z.val).mp hx
  have h2 : (2 • Q) ∈ (coboundary G A).ker := by
    change coboundary G A (2 • Q) = 0
    rw [map_nsmul, hQ]
    exact z.property
  change QuotientAddGroup.mk' (coboundary I (torsionTwo A)).range
    (restrictCocycle I ((torsionCocyclesEquiv G A) z)) = 0
  have e : restrictCocycle I ((torsionCocyclesEquiv G A) z) = 0 := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    change z.val.val g.val = 0
    rw [← hQ]
    change g.val • Q - Q = 0
    exact sub_eq_zero.mpr (fixes Q ((fixed_iff G A _).mp h2) g)
  rw [e, map_zero]

end Cohomology

variable {k : Type} [Field k] [CharP k 3] [Finite k] (ν : FinitePlace k)
local notation "K" => FieldAt (some ν : Place k)

/-- The absolute inertia action on the two-torsion coefficient module is
trivial at good reduction. -/
theorem absoluteInertia_fixes_two (W : WeierstrassCurve K) [W.HasGoodReduction (integers K)]
    (σ : absoluteInertia ν) (Q : torsionTwo (Points W (SeparableClosure K))) : σ.val • Q = Q := by
  apply Subtype.ext
  apply absoluteInertia_fixes_half ν W Q.val σ
  rw [show 2 • Q.val = 0 from Q.property, smul_zero]

/-- Milne's unramifiedness inclusion for the actual completion, inertia
group, Kummer cochains and every good Weierstrass curve in characteristic
three. -/
theorem kummer_trivial_on_inertia (W : WeierstrassCurve K) [W.HasGoodReduction (integers K)]
    (x : HOneTwo (geometricCoboundary W)) (hx : x ∈ (forget (geometricCoboundary W)).ker) :
    TrivialOn (absoluteInertia ν) x :=
  trivialOn_of_fixed_halves (absoluteInertia ν)
    (fun Q hQ g => absoluteInertia_fixes_half ν W Q g (hQ g.val)) x hx

end
end Fpt.MilneGoodReduction
