import Fpt.References.MilneLocalEuler.PermutationSplittingOrder

/-! Embed degree-one cohomology of elliptic two-torsion in characters of
the stabilizers of the three nonzero points. We keep the evaluation rule
on cocycles explicit in order to control ramification under this embedding. -/
namespace Fpt.MilneSelmer
noncomputable section
open Fpt.Kummer Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro MulAction

section Permutation
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]

/-- Evaluating on the stabilizers of all points detects a permutation-module class. -/
theorem evaluations_injective :
    Function.Injective (fun c : continuousHOne G (Functions X) => fun x : X => evaluate x c) := by
  intro u v he
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions X)).range u
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions X)).range v
  apply (splitHOne G X).injective
  funext i
  let r : i.orbit := ⟨i.out, orbitRel.Quotient.mem_orbit.mpr i.out_eq'⟩
  apply (transitiveEquiv r).injective
  apply ContinuousMonoidHom.ext
  intro h
  let t : stabilizer G i.out := ⟨h.val, congrArg Subtype.val h.property⟩
  exact congrArg (fun c : Character (stabilizer G i.out) => c.toMul t) (congrFun he i.out)

end Permutation

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DiscreteTopology V]
  [DistribMulAction G V] [ContinuousSMul G V]

/-- Vanishing on a subgroup acting trivially persists under conjugation. -/
theorem vanishes_conjugate (c : cocycles G V) (g i : G) (h : c.val i = 0)
    (fixes : ∀ v : V, i • v = v) : c.val (g * i * g⁻¹) = 0 := by
  have h1 : c.val 1 = 0 := by simpa only [one_mul, one_smul, left_eq_add] using c.property.2 1 1
  calc
    c.val (g * i * g⁻¹) = c.val g + g • c.val g⁻¹ := by
      rw [c.property.2, c.property.2 g i, h, smul_zero, add_zero, mul_smul, fixes]
    _ = c.val (g * g⁻¹) := (c.property.2 g g⁻¹).symm
    _ = 0 := by rw [mul_inv_cancel, h1]

variable [Module (ZMod 2) V] [Fintype (NonzeroPoints V)] (three : Nat.card (NonzeroPoints V) = 3)
local notation "X" => NonzeroPoints V

/-- The stabilizer characters associated with a class, one for each
nonzero two-torsion point. -/
def stabilizerCharacters (c : continuousHOne G V) (x : X) : Character (stabilizer G x) :=
  evaluate x ((permutationHOneEquiv G V three).symm (0,c))

theorem stabilizerCharacters_injective : Function.Injective (stabilizerCharacters (G:=G) three) := by
  intro c d h
  exact congrArg Prod.snd ((permutationHOneEquiv G V three).symm.injective (evaluations_injective h))

/-- At any group element fixing the chosen point a vanishing cocycle
gives the identity character value. -/
theorem stabilizerCharacters_eq_one (z : cocycles G V) (x : X) (h : stabilizer G x)
    (hz : z.val h.val = 0) :
    (stabilizerCharacters three (QuotientAddGroup.mk' _ z) x).toMul h = 1 := by
  let s := splitCocyclesEquiv (permutationSplitting V three) (permutationSplitting_smul V three (G:=G))
  let p := (AddMonoidHom.id (Character G)).prodMap (QuotientAddGroup.mk' (coboundary G V).range)
  let c := s.symm (0,z)
  have hc : (permutationHOneEquiv G V three).symm (0, QuotientAddGroup.mk' _ z) = QuotientAddGroup.mk' _ c := by
    apply (permutationHOneEquiv G V three).symm_apply_eq.mpr
    exact (congrArg p (s.apply_symm_apply (0,z))).symm
  unfold stabilizerCharacters
  rw [hc, evaluate_mk]
  change Multiplicative.ofAdd (((permutationSplitting V three).symm (0,z.val h.val)) x) = 1
  rw [hz, show ((0,0) : ZMod 2 × V) = 0 from rfl, map_zero]
  rfl

end
end Fpt.MilneSelmer
