import Fpt.References.MilneGoodReduction.LocalCondition

/-! At good reduction a two-primary Weil–Châtelet class represented by a
cocycle vanishing on inertia is trivial. Reduction to the two-torsion
Kummer condition uses the fact that inertia fixes a half of a fixed point. -/
namespace Fpt.MilneDuality
open Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.MilneGoodReduction
noncomputable section
attribute [local instance] Classical.decEq
set_option synthInstance.maxHeartbeats 150000

section Cohomology
variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A] (I : Subgroup G)
local notation "Z" => cocycles G A
local notation "δ" => coboundary G A
local notation "cl" => QuotientAddGroup.mk' (AddMonoidHom.range δ)

variable (halving : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
  (fixed_half : ∀ (R : A) (g : I), g.val • ((2 : ℕ) • R) = (2 : ℕ) • R → g.val • R = R)
  (detect : ∀ t : HOneTwo (coboundary G A), TrivialOn I t → forget (coboundary G A) t = 0)

include halving fixed_half detect in
private theorem class_zero_of_two_nsmul (z : Z)
    (vanishes : ∀ g : I, z.val g.val = 0) (killed : (2 : ℕ) • cl z = 0) : cl z = 0 := by
  have twice : cl ((2 : ℕ) • z) = 0 := (map_nsmul cl 2 z).trans killed
  obtain ⟨Q, hQ⟩ := (QuotientAddGroup.eq_zero_iff ((2 : ℕ) • z)).mp twice
  obtain ⟨R, hR⟩ := halving Q
  have hdiv : (2 : ℕ) • R = Q := hR
  have fixed (g : I) : g.val • R = R := by
    apply fixed_half R g
    rw [hdiv]
    apply sub_eq_zero.mp
    exact (congrArg (fun c : Z => c.val g.val) hQ).trans (by
      change (2 : ℕ) • z.val g.val = 0
      rw [vanishes g, nsmul_zero])
  let c : torsionTwo Z := ⟨z - δ R, by
    change (2 : ℕ) • (z - δ R) = 0
    rw [nsmul_sub, ← map_nsmul δ, hdiv, hQ, sub_self]⟩
  let t : HOneTwo δ := QuotientAddGroup.mk' (boundaryTwo δ).range c
  have hres : restrictCocycle I ((torsionCocyclesEquiv G A) c) = 0 := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    change z.val g.val - (g.val • R - R) = 0
    rw [vanishes g, fixed g, sub_self, sub_zero]
  have unramified : TrivialOn I t := by
    change QuotientAddGroup.mk' _ (restrictCocycle I ((torsionCocyclesEquiv G A) c)) = 0
    rw [hres, map_zero]
  have hzero : forget δ t = 0 := detect t unramified
  have cobZero : cl (δ R) = 0 := (QuotientAddGroup.eq_zero_iff (δ R)).mpr ⟨R, rfl⟩
  have heq : forget δ t = cl z :=
    (map_sub cl z (δ R)).trans ((congrArg (cl z - ·) cobZero).trans (sub_zero _))
  exact heq.symm.trans hzero

include halving fixed_half detect in
private theorem class_zero_of_pow_two (n : ℕ) (z : Z)
    (vanishes : ∀ g : I, z.val g.val = 0) (killed : (2 ^ n : ℕ) • cl z = 0) : cl z = 0 := by
  induction n generalizing z with
  | zero => simpa only [pow_zero, one_nsmul] using killed
  | succ n ih =>
    apply class_zero_of_two_nsmul I halving fixed_half detect z vanishes
    have h : cl ((2 : ℕ) • z) = 0 := ih _ (fun g => by
      change (2 : ℕ) • z.val g.val = 0
      rw [vanishes g, nsmul_zero]) (by
      rw [map_nsmul cl, ← mul_nsmul, ← pow_succ']
      exact killed)
    exact (map_nsmul cl 2 z).symm.trans h

end Cohomology

variable {k : Type} [Field k] [CharP k 3] [Finite k] (ν : FinitePlace k)
local notation "K" => FieldAt (some ν : Place k)

set_option maxHeartbeats 1500000 in
/-- A two-primary class represented by a cocycle vanishing on the
absolute inertia group is zero at good reduction. -/
theorem local_class_zero_of_pow_two (W : WeierstrassCurve K) [W.IsElliptic]
    [W.HasGoodReduction (integers K)] (n : ℕ)
    (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))
    (vanishes : ∀ g : absoluteInertia ν, z.val g.val = 0)
    (killed : (2 ^ n : ℕ) • QuotientAddGroup.mk' (geometricCoboundary W).range z = 0) :
    QuotientAddGroup.mk' (geometricCoboundary W).range z = 0 := by
  let : CharP K 3 := charP_of_injective_ringHom (inclusion (some ν : Place k)).injective 3
  exact class_zero_of_pow_two (absoluteInertia ν) (geometric_doubling W)
    (absoluteInertia_fixes_half ν W) (fun t h => (kummer_iff_unramified ν W t).mpr h) n z vanishes killed

end
end Fpt.MilneDuality
