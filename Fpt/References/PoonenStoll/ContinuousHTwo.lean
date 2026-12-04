import Fpt.References.PoonenStoll.Connecting
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Continuous H² and restriction of Brauer classes in the homogeneous-space
definition of the Cassels–Tate pairing. The cocycles here are the same
continuous inhomogeneous 2-cocycles used in the Picard connecting map. -/

namespace Fpt.PoonenStoll.Connecting
noncomputable section

variable {G H J D E F : Type*}
  [Group G] [TopologicalSpace G] [ContinuousMul G]
  [Group H] [TopologicalSpace H] [ContinuousMul H]
  [Group J] [TopologicalSpace J] [ContinuousMul J]
  [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D]
  [DistribMulAction G D] [ContinuousSMul G D]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [DistribMulAction H E] [ContinuousSMul H E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [DistribMulAction J F] [ContinuousSMul J F]

/-- Continuous second cohomology in additive notation. -/
abbrev hTwo (G D : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G]
    [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D]
    [DistribMulAction G D] [ContinuousSMul G D] :=
  (twoCocycles G D) ⧸ (differential : C(G,D) →+ twoCocycles G D).range

variable (r : H →ₜ* G) (f : D →+ E) (hf : Continuous f)
  (eqv : ∀ (h : H) (d : D), f (r h • d) = h • f d)

/-- Restriction and coefficient change on continuous 1-cochains. -/
def mapOneCochains (u : C(G,D)) : C(H,E) :=
  ⟨fun h => f (u (r h)), hf.comp (u.continuous.comp r.continuous)⟩

/-- Restriction and coefficient change on continuous 2-cocycles. -/
def mapTwoCocycles : twoCocycles G D →+ twoCocycles H E where
  toFun u := ⟨⟨fun s => f (u.val (r s.1, r s.2)),
    hf.comp (u.val.continuous.comp
      ((r.continuous.comp continuous_fst).prodMk (r.continuous.comp continuous_snd)))⟩, by
    intro g h t
    change f (u.val (r g,r h)) + f (u.val (r (g*h),r t)) =
      g • f (u.val (r h,r t)) + f (u.val (r g,r (h*t)))
    rw [map_mul, map_mul, ← map_add, u.property, map_add, eqv]⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => f.map_zero)
  map_add' u v := Subtype.ext (ContinuousMap.ext fun _ => f.map_add _ _)

theorem mapTwoCocycles_differential (u : C(G,D)) :
    mapTwoCocycles r f hf eqv (differential u) = differential (mapOneCochains r f hf u) := by
  apply Subtype.ext
  ext ⟨g,h⟩
  change f (u (r g) + r g • u (r h) - u (r g*r h)) =
    f (u (r g)) + g • f (u (r h)) - f (u (r (g*h)))
  rw [map_mul r g h, map_sub f, map_add f, eqv]

/-- The induced homomorphism in continuous H². -/
def mapHTwo : hTwo G D →+ hTwo H E :=
  QuotientAddGroup.map _ _ (mapTwoCocycles r f hf eqv) (by
    rintro u ⟨v,rfl⟩
    exact ⟨_, (mapTwoCocycles_differential r f hf eqv v).symm⟩)

@[simp] theorem mapHTwo_mk (u : twoCocycles G D) :
    mapHTwo r f hf eqv (QuotientAddGroup.mk' _ u) =
      QuotientAddGroup.mk' _ (mapTwoCocycles r f hf eqv u) := rfl

/-- Restricting along two field embeddings successively gives the restriction
along their composite. -/
theorem mapHTwo_comp (s : J →ₜ* H) (k : E →+ F) (hk : Continuous k)
    (eqk : ∀ (j : J) (e : E), k (s j • e) = j • k e) :
    (mapHTwo s k hk eqk).comp (mapHTwo r f hf eqv) =
      mapHTwo (r.comp s) (k.comp f) (hk.comp hf)
        (fun j d => (congrArg k (eqv (s j) d)).trans (eqk j (f d))) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective
    (differential : C(G,D) →+ twoCocycles G D).range x
  rfl

theorem mapHTwo_id : mapHTwo (ContinuousMonoidHom.id G) (AddMonoidHom.id D)
    continuous_id (fun _ _ => rfl) = AddMonoidHom.id (hTwo G D) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective
    (differential : C(G,D) →+ twoCocycles G D).range x
  rfl

end
end Fpt.PoonenStoll.Connecting
