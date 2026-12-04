import Fpt.References.MilneCasselsTate.ShapiroHTwo
import Fpt.References.MilneTate.CupOrbitTransfer

/-! Continuous H² of E[2] is detected on the stabilizers of the
three nonidentity points, with the trivial sign module as coefficients. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro Fpt.MilneTate Fpt.PoonenStoll.Connecting MulAction
noncomputable section
section Orbits
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [Finite X]

private def orbitProjection (i : orbitRel.Quotient G X) : Functions X →+ Functions i.orbit where
  toFun f x := f x.val
  map_zero' := rfl
  map_add' _ _ := rfl

private def orbitHTwo (i : orbitRel.Quotient G X) : hTwo G (Functions X) →+ hTwo G (Functions i.orbit) :=
  mapHTwo (ContinuousMonoidHom.id G) (orbitProjection i) continuous_of_discreteTopology
    (fun _ _ => rfl)

private theorem orbit_zero (z : hTwo G (Functions X)) (i : orbitRel.Quotient G X)
    (hz : ∀ x : X, stabilizerHTwo x z = 0) : orbitHTwo i z = 0 := by
  let r := orbitRepresentative i
  let j : stabilizer G r →ₜ* stabilizer G r.val := {
    toFun g := ⟨g,congrArg Subtype.val g.property⟩
    map_one' := rfl
    map_mul' _ _ := rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let res := mapHTwo j (AddMonoidHom.id MuTwo) continuous_id (fun _ _ => rfl)
  have eq : stabilizerHTwo r (orbitHTwo i z) = res (stabilizerHTwo r.val z) := by
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,Functions X) →+ _).range z
    rfl
  apply (transitive_stabilizerHTwo_injective r)
  rw [map_zero, eq, hz, map_zero]

/-- Evaluating the restricted H² cocycle at every point detects its
class, including when the G-set has several orbits. -/
theorem permutationHTwo_zero_of_stabilizers (z : hTwo G (Functions X))
    (hz : ∀ x : X, stabilizerHTwo x z = 0) : z = 0 := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,Functions X) →+ _).range z
  have h (i : orbitRel.Quotient G X) := (QuotientAddGroup.eq_zero_iff _).mp (orbit_zero _ i hz)
  let b (i : orbitRel.Quotient G X) := (h i).choose
  let c : C(G,Functions X) := ⟨fun g => (splitFunctions G X).symm (fun i => b i g), by
    apply continuous_pi
    intro x
    let p := selfEquivSigmaOrbits' G X x
    exact (continuous_apply p.2).comp (b p.1).continuous⟩
  have val (g : G) (i : orbitRel.Quotient G X) (x : i.orbit) : c g x.val = b i g x :=
    congrFun (congrFun ((splitFunctions G X).apply_symm_apply (fun i => b i g)) i) x
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨c,Subtype.ext (ContinuousMap.ext (fun ⟨g,hg⟩ => (splitFunctions G X).injective ?_))⟩
  funext i x
  change c g x.val + c hg (g⁻¹ • x).val - c (g*hg) x.val = u.val (g,hg) x.val
  rw [val,val,val]
  exact congrArg (fun v : twoCocycles G (Functions i.orbit) => v.val (g,hg) x) (h i).choose_spec
end Orbits

section Elliptic
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DiscreteTopology V]
  [DistribMulAction G V] [ContinuousSMul G V] [Module (ZMod 2) V]
  [Fintype (NonzeroPoints V)] (three : Nat.card (NonzeroPoints V) = 3)

private def permutationInclusion : V →+ Functions (NonzeroPoints V) :=
  (permutationSplitting V three).symm.toAddMonoidHom.comp
    ((0 : V →+ ZMod 2).prod (AddMonoidHom.id V))

private theorem permutationInclusion_smul (g : G) (v : V) :
    permutationInclusion three (g • v) = g • permutationInclusion three v := by
  apply (permutationSplitting V three).injective
  rw [permutationSplitting_smul]
  simp [permutationInclusion]

/-- Inclusion of elliptic two-torsion in the sign permutation module on
its nonzero points, on continuous degree-two cohomology. -/
def ellipticPermutationHTwo : hTwo G V →+ hTwo G (Functions (NonzeroPoints V)) :=
  mapHTwo (ContinuousMonoidHom.id G) (permutationInclusion three) continuous_of_discreteTopology
    (permutationInclusion_smul three)

/-- Evaluate the elliptic two-torsion vector in the sign coordinate
indexed by a nonzero geometric point. -/
def torsionSignAt (r : NonzeroPoints V) : V →+ MuTwo where
  toFun v := permutationInclusion three v r
  map_zero' := congrFun (permutationInclusion three).map_zero r
  map_add' v w := congrFun ((permutationInclusion three).map_add v w) r

theorem torsionSignAt_invariant (r : NonzeroPoints V) (h : stabilizer G r) (v : V) :
    torsionSignAt three r (h.val • v) = torsionSignAt three r v := by
  change permutationInclusion three (h.val • v) r = permutationInclusion three v r
  rw [permutationInclusion_smul,Shapiro.smul_apply,show h.val⁻¹ • r = r from (h⁻¹).property]

theorem stabilizerHTwo_permutation (r : NonzeroPoints V) (z : hTwo G V) :
    stabilizerHTwo r (ellipticPermutationHTwo three z) =
      mapHTwo (⟨(stabilizer G r).subtype,continuous_subtype_val⟩ : stabilizer G r →ₜ* G)
        (torsionSignAt three r) continuous_of_discreteTopology (torsionSignAt_invariant three r) z := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,V) →+ _).range z
  rfl

theorem ellipticPermutationHTwo_injective : Function.Injective (ellipticPermutationHTwo (G := G) three) := by
  let f := (AddMonoidHom.snd (ZMod 2) V).comp (permutationSplitting V three).toAddMonoidHom
  have eqv (g : G) (v : Functions (NonzeroPoints V)) : f (g • v) = g • f v :=
    congrArg Prod.snd (permutationSplitting_smul V three g v)
  let retraction := mapHTwo (ContinuousMonoidHom.id G) f continuous_of_discreteTopology eqv
  apply Function.LeftInverse.injective (g := retraction)
  intro z
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,V) →+ _).range z
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact congrArg Prod.snd ((permutationSplitting V three).apply_symm_apply (0,u.val t))

/-- Evaluations on stabilizers of geometric nonzero two-torsion detect
H²(G,E[2]) through scalar sign cohomology. -/
theorem ellipticHTwo_zero_of_stabilizers (z : hTwo G V)
    (hz : ∀ x : NonzeroPoints V, stabilizerHTwo x (ellipticPermutationHTwo three z) = 0) : z = 0 :=
  (ellipticPermutationHTwo_injective three) ((permutationHTwo_zero_of_stabilizers _ hz).trans (map_zero _).symm)
end Elliptic
end
end Fpt.MilneCasselsTate
