import Fpt.References.MilneTate.CupPermutation
import Fpt.References.MilneLocalEuler.Shapiro

/-! Decomposing a finite Galois permutation set into orbits splits the
dot-product cup as a finite sum. Nondegeneracy may therefore be verified
on each transitive orbit separately. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.MilneLocalEuler.Shapiro Fpt.PoonenStoll.Connecting MulAction
noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [Fintype X]
local notation "Ω" => orbitRel.Quotient G X
variable [Fintype (orbitRel.Quotient G X)] [∀ i : orbitRel.Quotient G X, Fintype i.orbit]

theorem permutationDot_orbits (f t : Functions X) :
    permutationDot X f t = ∑ i : Ω, permutationDot i.orbit (splitFunctions G X f i) (splitFunctions G X t i) := by
  change (∑ x, f x * t x) = ∑ i : Ω, ∑ x : i.orbit, f x.val * t x.val
  let u := fun p : (Σ i : Ω, i.orbit) => f p.2.val * t p.2.val
  exact (Equiv.sum_comp (selfEquivSigmaOrbits' G X) u).trans (Fintype.sum_sigma u)

private def orbitPart (i : Ω) (z : cocycles G (Functions X)) : cocycles G (Functions i.orbit) :=
  ⟨fun g => splitFunctions G X (z.val g) i, by
    apply continuous_pi
    intro x
    exact (continuous_apply x.val).comp z.property.1,
   fun g h => funext fun x => congrFun (z.property.2 g h) x.val⟩

private def evalTwo (gh : G×G) : twoCocycles G MuTwo →+ MuTwo where
  toFun c := c.val gh
  map_zero' := rfl
  map_add' _ _ := rfl

theorem permutationCup_orbits (x y : continuousHOne G (Functions X)) :
    cup11 (permutationDot X) permutationDot_equivariant x y = ∑ i : Ω,
      cup11 (permutationDot i.orbit) permutationDot_equivariant (splitHOne G X x i) (splitHOne G X y i) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions X)).range x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions X)).range y
  change QuotientAddGroup.mk' _ (cupCocycle (permutationDot X) permutationDot_equivariant z t) =
    ∑ i : Ω, QuotientAddGroup.mk' _ (cupCocycle (permutationDot i.orbit) permutationDot_equivariant
      (orbitPart i z) (orbitPart i t))
  rw [← map_sum]
  apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  change permutationDot X (z.val g) (g • t.val h) = evalTwo (g,h) _
  rw [map_sum]
  exact permutationDot_orbits (z.val g) (g • t.val h)

theorem permutationCup_radical_zero_of_orbits {C : Type*} [AddCommGroup C] (inv : hTwo G MuTwo →+ C)
    (sep : ∀ (i : Ω) (u : continuousHOne G (Functions i.orbit)),
      (∀ v, inv (cup11 (permutationDot i.orbit) permutationDot_equivariant u v) = 0) → u = 0)
    (x : continuousHOne G (Functions X))
    (hx : ∀ y, inv (cup11 (permutationDot X) permutationDot_equivariant x y) = 0) : x = 0 := by
  classical
  let e := splitHOne G X
  apply e.injective
  rw [map_zero]
  funext i
  apply sep
  intro v
  let c : (j : Ω) → continuousHOne G (Functions j.orbit) := Pi.single i v
  have h := hx (e.symm c)
  rw [permutationCup_orbits] at h
  change inv (∑ j : Ω, cup11 (permutationDot j.orbit) permutationDot_equivariant
    (e x j) (e (e.symm c) j)) = 0 at h
  rw [e.apply_symm_apply,Finset.sum_eq_single i] at h
  · simpa [c] using h
  · intro j _ hj
    simp [c,Pi.single_eq_of_ne hj]
  · simp

end
end Fpt.MilneTate
