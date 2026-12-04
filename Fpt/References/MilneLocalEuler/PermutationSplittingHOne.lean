import Fpt.References.MilneLocalEuler.PermutationSplitting

/-! Passing from the permutation module to continuous cohomology. The
trivial summand contributes continuous quadratic characters, and the other
summand contributes the usual cohomology of the two-torsion representation. -/

namespace Fpt.MilneLocalEuler
open Fpt.Kummer Shapiro
noncomputable section

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
  [DistribMulAction G V] [ContinuousSMul G V]

section
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]
  (e : A ≃+ ZMod 2 × V)
  (he : ∀ (g : G) a, e (g • a) = ((e a).1, g • (e a).2))

include e he

private def splitCharacter (c : cocycles G A) : Character G :=
  Additive.ofMul {
    toFun g := Multiplicative.ofAdd (e (c.val g)).1
    map_one' := by
      have h : c.val 1 = 0 := by
        simpa only [one_mul, one_smul, left_eq_add] using c.property.2 1 1
      change (e (c.val 1)).1 = 0
      rw [h, map_zero]; rfl
    map_mul' g h := by
      change (e (c.val (g*h))).1 = (e (c.val g)).1 + (e (c.val h)).1
      rw [c.property.2, map_add, he]; rfl
    continuous_toFun := continuous_fst.comp ((continuous_of_discreteTopology (f := e)).comp c.property.1) }

private def splitCocycle (c : cocycles G A) : cocycles G V :=
  ⟨fun g => (e (c.val g)).2, continuous_snd.comp ((continuous_of_discreteTopology (f := e)).comp c.property.1),
    fun g h => by change (e (c.val (g*h))).2 = _; rw [c.property.2, map_add, he]; rfl⟩

/-- In degree one the trivial coefficient contributes an ordinary character. -/
def splitCocyclesEquiv : cocycles G A ≃+ Character G × cocycles G V where
  toFun c := (splitCharacter e he c, splitCocycle e he c)
  invFun q := ⟨fun g => e.symm ((q.1.toMul g).toAdd, q.2.val g),
    (continuous_of_discreteTopology (f := e.symm)).comp (q.1.toMul.continuous.prodMk q.2.property.1),
    fun g h => by
      apply e.injective
      simp only [AddEquiv.apply_symm_apply, map_add, he, map_mul, q.2.property.2]
      rfl⟩
  left_inv c := Subtype.ext (funext fun g => e.symm_apply_apply (c.val g))
  right_inv q := by
    apply Prod.ext
    · apply ContinuousMonoidHom.ext
      intro g
      exact congrArg (fun t : ZMod 2 × V => t.1) (e.apply_symm_apply ((q.1.toMul g).toAdd, q.2.val g))
    · apply Subtype.ext
      exact funext fun g => congrArg (fun t : ZMod 2 × V => t.2) (e.apply_symm_apply ((q.1.toMul g).toAdd, q.2.val g))
  map_add' c d := by
    apply Prod.ext
    · apply ContinuousMonoidHom.ext
      intro g
      exact congrArg (fun t : ZMod 2 × V => t.1) (e.map_add (c.val g) (d.val g))
    · apply Subtype.ext
      exact funext fun g => congrArg (fun t : ZMod 2 × V => t.2) (e.map_add (c.val g) (d.val g))

private theorem split_coboundary (a : A) :
    splitCocyclesEquiv e he (coboundary G A a) = (0, coboundary G V (e a).2) := by
  apply Prod.ext
  · apply ContinuousMonoidHom.ext
    intro g
    change (e (g • a - a)).1 = 0
    rw [map_sub, he]; exact sub_self _
  · apply Subtype.ext
    funext g
    change (e (g • a - a)).2 = g • (e a).2 - (e a).2
    rw [map_sub, he]; rfl

/-- A split trivial summand passes to the quotient by continuous coboundaries. -/
def splitHOneEquiv : continuousHOne G A ≃+ Character G × continuousHOne G V := by
  let s := splitCocyclesEquiv e he
  let p := (AddMonoidHom.id (Character G)).prodMap (QuotientAddGroup.mk' (coboundary G V).range)
  apply QuotientAddGroup.liftEquiv _ (φ := p.comp s.toAddMonoidHom)
  · rintro ⟨χ,q⟩
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G V).range q
    exact ⟨s.symm (χ,c), congrArg p (s.apply_symm_apply (χ,c))⟩
  · ext c
    constructor
    · rintro ⟨a,rfl⟩
      change p (splitCocyclesEquiv e he (coboundary G A a)) = 0
      rw [split_coboundary]
      exact Prod.ext rfl ((QuotientAddGroup.eq_zero_iff _).mpr ⟨(e a).2,rfl⟩)
    · intro hc
      change p (s c) = 0 at hc
      have hz : (s c).1 = 0 := congrArg Prod.fst hc
      obtain ⟨v,hv⟩ := (QuotientAddGroup.eq_zero_iff (s c).2).mp (congrArg Prod.snd hc)
      refine ⟨e.symm (0,v), s.injective ?_⟩
      change splitCocyclesEquiv e he (coboundary G A (e.symm (0,v))) = s c
      rw [split_coboundary, e.apply_symm_apply]
      exact Prod.ext hz.symm hv

/-- The invariants of the permutation representation split in the same way. -/
def splitFixedEquiv : (coboundary G A).ker ≃+ ZMod 2 × (coboundary G V).ker where
  toFun a := ((e a.val).1, ⟨(e a.val).2, (fixed_iff G V _).mpr fun g =>
    congrArg Prod.snd ((he g a.val).symm.trans (congrArg e ((fixed_iff G A a.val).mp a.property g)))⟩)
  invFun q := ⟨e.symm (q.1,q.2.val), (fixed_iff G A _).mpr fun g => by
    apply e.injective
    rw [he, e.apply_symm_apply]
    exact Prod.ext rfl ((fixed_iff G V _).mp q.2.property g)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv q := Prod.ext (congrArg (fun t : ZMod 2 × V => t.1) (e.apply_symm_apply (q.1,q.2.val)))
    (Subtype.ext (congrArg (fun t : ZMod 2 × V => t.2) (e.apply_symm_apply (q.1,q.2.val))))
  map_add' a b := Prod.ext (congrArg (fun t : ZMod 2 × V => t.1) (e.map_add a.val b.val))
    (Subtype.ext (congrArg (fun t : ZMod 2 × V => t.2) (e.map_add a.val b.val)))

end

variable (G V) [Module (ZMod 2) V] [Fintype (NonzeroPoints V)]

def permutationHOneEquiv (hthree : Nat.card (NonzeroPoints V) = 3) :
    continuousHOne G (Functions (NonzeroPoints V)) ≃+ Character G × continuousHOne G V :=
  splitHOneEquiv (permutationSplitting V hthree) (permutationSplitting_smul V hthree)

def permutationFixedEquiv (hthree : Nat.card (NonzeroPoints V) = 3) :
    (coboundary G (Functions (NonzeroPoints V))).ker ≃+ ZMod 2 × (coboundary G V).ker :=
  splitFixedEquiv (permutationSplitting V hthree) (permutationSplitting_smul V hthree)

end
end Fpt.MilneLocalEuler
