import Fpt.References.PoonenStoll.ContinuousHTwo

/-! The exactness at the middle term in the two Brauer rows of
Poonen–Stoll §3.1. If the image of a 2-cocycle is a coboundary,
lift its 1-cochain and subtract that coboundary before lifting values
through the injective coefficient map. The coefficients in Galois
cohomology carry the discrete topology. -/

namespace Fpt.PoonenStoll.Connecting
open QuotientAddGroup
noncomputable section

variable {G C F P : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
  [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction G C] [DistribMulAction G F] [DistribMulAction G P]
  [ContinuousSMul G C] [ContinuousSMul G F] [ContinuousSMul G P]

variable (i : C →+ F) (π : F →+ P)
  (ei : ∀ (g : G) c, i (g • c) = g • i c)
  (eπ : ∀ (g : G) f, π (g • f) = g • π f)

include ei in
omit [ContinuousMul G] [ContinuousSMul G C] [ContinuousSMul G F] in
private theorem liftTwo_of_mem_range (hi : Function.Injective i) (z : twoCocycles G F)
    (hz : ∀ t : G × G, z.val t ∈ i.range) :
    ∃ w : twoCocycles G C, ∀ t : G × G, i (w.val t) = z.val t := by
  classical
  let sec (f : F) : C := if hf : f ∈ i.range then hf.choose else 0
  have hsec (t : G × G) : i (sec (z.val t)) = z.val t := by
    simpa only [sec, dite_eq_left (hz t)] using (hz t).choose_spec
  let w : C(G × G, C) := ⟨fun t => sec (z.val t),
    (continuous_of_discreteTopology (f := sec)).comp z.val.continuous⟩
  refine ⟨⟨w, ?_⟩, hsec⟩
  intro g h t
  apply hi
  change i (sec (z.val (g,h)) + sec (z.val (g*h,t))) =
    i (g • sec (z.val (h,t)) + sec (z.val (g,h*t)))
  rw [map_add, map_add, ei, hsec, hsec, hsec, hsec, z.property]

/-- For a short exact sequence of discrete Galois modules, the induced
sequence on continuous H² is exact at the middle term. Applied to
constants inside rational functions this gives the exactness used in
the Brauer evaluation diagram, both globally and at every completion. -/
theorem range_mapHTwo_eq_ker (hi : Function.Injective i) (hπ : Function.Surjective π)
    (exact : i.range = π.ker) :
    (mapHTwo (ContinuousMonoidHom.id G) i continuous_of_discreteTopology ei).range =
      (mapHTwo (ContinuousMonoidHom.id G) π continuous_of_discreteTopology eπ).ker := by
  classical
  let r := ContinuousMonoidHom.id G
  let ic := mapTwoCocycles r i continuous_of_discreteTopology ei
  let pc := mapTwoCocycles r π continuous_of_discreteTopology eπ
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := mk'_surjective (differential : C(G,C) →+ _).range y
    change mk' (differential : C(G,P) →+ _).range (pc (ic u)) = 0
    have hzero : pc (ic u) = 0 := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change π (i (u.val t)) = 0
      have h : i (u.val t) ∈ i.range := ⟨_, rfl⟩
      rwa [exact] at h
    rw [hzero, map_zero]
  · intro hx
    obtain ⟨u, rfl⟩ := mk'_surjective (differential : C(G,F) →+ _).range x
    change mk' (differential : C(G,P) →+ _).range (pc u) = 0 at hx
    obtain ⟨v, hv⟩ := (eq_zero_iff _).mp hx
    let t : C(G,F) := ⟨fun g => (hπ (v g)).choose,
      (continuous_of_discreteTopology (f := fun p => (hπ p).choose)).comp v.continuous⟩
    have ht (g : G) : π (t g) = v g := (hπ (v g)).choose_spec
    let z := u - differential t
    have hz (gh : G × G) : z.val gh ∈ i.range := by
      rw [exact]
      obtain ⟨g, h⟩ := gh
      have he := congrArg (fun w : twoCocycles G P => w.val (g,h)) hv
      change v g + g • v h - v (g*h) = π (u.val (g,h)) at he
      change π (u.val (g,h) - (t g + g • t h - t (g*h))) = 0
      rw [map_sub, map_sub, map_add, eπ, ht, ht, ht, he, sub_self]
    obtain ⟨w, hw⟩ := liftTwo_of_mem_range i ei hi z hz
    refine ⟨mk' (differential : C(G,C) →+ _).range w, ?_⟩
    change mk' (differential : C(G,F) →+ _).range (ic w) = mk' _ u
    have hw' : ic w = z := Subtype.ext (ContinuousMap.ext hw)
    have hd : mk' (differential : C(G,F) →+ _).range (differential t) = 0 :=
      (eq_zero_iff _).mpr ⟨t, rfl⟩
    rw [hw', show z = u - differential t from rfl, map_sub, hd, sub_zero]

end
end Fpt.PoonenStoll.Connecting
