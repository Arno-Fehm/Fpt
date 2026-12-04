import Fpt.References.PoonenStoll.BrauerExact

/-! For a short exact sequence of discrete Galois modules, vanishing of
degree-one cohomology in the quotient makes the first degree-two map
injective. We give the continuous cochain construction used with
Hilbert 90 and the square map. -/
namespace Fpt.MilneTate
open Fpt.PoonenStoll.Connecting QuotientAddGroup
noncomputable section
variable {G A B C : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]
  [ContinuousSMul G A] [ContinuousSMul G B] [ContinuousSMul G C]

theorem injective_mapHTwo_of_hOne_zero (i : A →+ B) (p : B →+ C)
    (ei : ∀ (g : G) a, i (g • a) = g • i a)
    (ep : ∀ (g : G) b, p (g • b) = g • p b)
    (hi : Function.Injective i) (hp : Function.Surjective p) (ex : i.range = p.ker)
    (hOne : ∀ c : C(G,C), (∀ g h, c g + g • c h = c (g*h)) →
      ∃ b : C, ∀ g, c g = g • b - b) :
    Function.Injective (mapHTwo (ContinuousMonoidHom.id G) i continuous_of_discreteTopology ei) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := mk'_surjective (differential : C(G,A) →+ _).range x
  obtain ⟨u,hu⟩ := (eq_zero_iff _).mp hx
  have du (g h : G) : u g + g • u h - u (g*h) = i (z.val (g,h)) :=
    congrArg (fun w : twoCocycles G B => w.val (g,h)) hu
  have pi_zero (a : A) : p (i a) = 0 := by
    have h : i a ∈ i.range := ⟨a,rfl⟩
    rwa [ex] at h
  let c : C(G,C) := ⟨fun g => p (u g),continuous_of_discreteTopology.comp u.continuous⟩
  have hc (g h : G) : c g + g • c h = c (g*h) := by
    apply sub_eq_zero.mp
    change p (u g) + g • p (u h) - p (u (g*h)) = 0
    rw [← ep, ← map_add, ← map_sub, du, pi_zero]
  obtain ⟨a,ha⟩ := hOne c hc
  obtain ⟨b,hb⟩ := hp a
  let t : C(G,B) := ⟨fun g => u g - (g • b - b),
    u.continuous.sub ((continuous_id.smul continuous_const).sub continuous_const)⟩
  have ht (g : G) : t g ∈ i.range := by
    rw [ex]
    change p (u g - (g • b - b)) = 0
    rw [map_sub,map_sub,ep,hb,show p (u g) = g • a - a from ha g,sub_self]
  let sec (y : B) : A := if hy : y ∈ i.range then hy.choose else 0
  let v : C(G,A) := ⟨fun g => sec (t g),
    (continuous_of_discreteTopology (f := sec)).comp t.continuous⟩
  have hv (g : G) : i (v g) = t g := by
    simpa only [v, ContinuousMap.coe_mk, sec, dite_eq_left (ht g)] using (ht g).choose_spec
  apply (eq_zero_iff _).mpr
  refine ⟨v,Subtype.ext (ContinuousMap.ext ?_)⟩
  rintro ⟨g,h⟩
  apply hi
  change i (v g + g • v h - v (g*h)) = i (z.val (g,h))
  rw [map_sub,map_add,ei,hv,hv,hv,← du]
  change u g - (g • b - b) + g • (u h - (h • b - b)) -
    (u (g*h) - ((g*h) • b - b)) = _
  rw [smul_sub,smul_sub,mul_smul]
  abel

end
end Fpt.MilneTate
