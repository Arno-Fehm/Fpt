import Fpt.References.MilneConstant.Restriction

/-! A class restricted from the rational function field is fixed by conjugation
on the splitting field. Consequently only the invariant part of upstairs
cohomology can detect the two-primary restriction image. -/
namespace Fpt.Kummer
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [DistribMulAction G A] [ContinuousSMul G A]
variable (N : Subgroup G) [N.Normal]

private def conjugateArgument (g : G) (n : N) : N :=
  ⟨g⁻¹ * n.1 * g, by simpa using Subgroup.Normal.conj_mem (inferInstance : N.Normal) n.1 n.2 g⁻¹⟩

private theorem conjugate_smul (g : G) (n : N) (a : A) :
    g • (conjugateArgument N g n • a) = n • (g • a) := by
  change g • ((g⁻¹ * n.1 * g) • a) = n.1 • (g • a)
  simp [mul_smul]

private def conjugateCocycle (g : G) : cocycles N A →+ cocycles N A where
  toFun z := ⟨fun n => g • z.val (conjugateArgument N g n), by
    refine ⟨continuous_const.smul (z.2.1.comp ?_),?_⟩
    · exact (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _
    · intro a b
      have h : conjugateArgument N g (a*b) = conjugateArgument N g a * conjugateArgument N g b := by
        apply Subtype.ext
        change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g)
        group
      change g • z.val (conjugateArgument N g (a*b)) =
        g • z.val (conjugateArgument N g a) + a • (g • z.val (conjugateArgument N g b))
      rw [h,z.2.2,smul_add,conjugate_smul]⟩
  map_zero' := by ext n; exact smul_zero g
  map_add' x y := by ext n; exact smul_add g _ _

/-- The action of an arithmetic automorphism on upstairs first cohomology. -/
def conjugateHOne (g : G) : continuousHOne N A →+ continuousHOne N A :=
  QuotientAddGroup.map _ _ (conjugateCocycle N g) (by
    rintro z ⟨a,rfl⟩
    refine ⟨g • a,?_⟩
    apply Subtype.ext
    funext n
    change n • (g • a) - g • a = g • (conjugateArgument N g n • a - a)
    rw [smul_sub,conjugate_smul])

theorem conjugateHOne_restrict (g : G) (x : continuousHOne G A) :
    conjugateHOne N g (restrictHOne N x) = restrictHOne N x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range x
  have cob : conjugateCocycle N g (restrictCocycle N z) =
      restrictCocycle N z + coboundary N A (z.val g) := by
    apply Subtype.ext
    funext n
    change g • z.val (conjugateArgument N g n).val = z.val n.val + (n.val • z.val g - z.val g)
    have comm : g * (conjugateArgument N g n).val = n.val * g := by
      change g * (g⁻¹ * n.val * g) = n.val * g
      group
    have h := congrArg z.val comm
    rw [z.2.2,z.2.2] at h
    calc
      _ = (z.val g + g • z.val (conjugateArgument N g n).val) - z.val g := by abel
      _ = _ := by rw [h]; abel
  let q := QuotientAddGroup.mk' (coboundary N A).range
  change q (conjugateCocycle N g (restrictCocycle N z)) = q (restrictCocycle N z)
  have hz : q (coboundary N A (z.val g)) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  rw [cob,map_add,hz,add_zero]

/-- Classes fixed by all automorphisms of the rational-function-field descent. -/
def invariantHOne : AddSubgroup (continuousHOne N A) :=
  ⨅ g : G, (conjugateHOne (A:=A) N g - AddMonoidHom.id _).ker

theorem restrict_mem_invariantHOne (x : continuousHOne G A) :
    restrictHOne N x ∈ invariantHOne N := by
  apply AddSubgroup.mem_iInf.mpr
  intro g
  exact sub_eq_zero.mpr (conjugateHOne_restrict N g x)


private def conjugationEnd : G →* AddMonoid.End (continuousHOne N A) where
  toFun := conjugateHOne N
  map_one' := by
    ext x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary N A).range x
    apply congrArg (QuotientAddGroup.mk' (coboundary N A).range)
    apply Subtype.ext
    funext n
    change (1:G) • z.val (conjugateArgument N 1 n) = z.val n
    rw [one_smul]
    exact congrArg z.val (Subtype.ext (by simp [conjugateArgument]))
  map_mul' g h := by
    ext x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary N A).range x
    apply congrArg (QuotientAddGroup.mk' (coboundary N A).range)
    apply Subtype.ext
    funext n
    change (g*h) • z.val (conjugateArgument N (g*h) n) =
      g • (h • z.val (conjugateArgument N h (conjugateArgument N g n)))
    rw [mul_smul]
    congr 3
    apply congrArg z.val
    apply Subtype.ext
    change (g*h)⁻¹ * n.1 * (g*h) = h⁻¹ * (g⁻¹ * n.1 * g) * h
    group

private theorem inner_conjugateHOne (g : N) (x : continuousHOne N A) : conjugateHOne N g.val x = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary N A).range x
  have cob : conjugateCocycle N g.val z = z + coboundary N A (z.val g) := by
    apply Subtype.ext
    funext n
    have comm : g * conjugateArgument N g.val n = n * g := by
      apply Subtype.ext
      change g.1 * (g.1⁻¹ * n.1 * g.1) = n.1 * g.1
      group
    have h := congrArg z.val comm
    rw [z.2.2,z.2.2] at h
    change g • z.val (conjugateArgument N g.val n) = z.val n + (n • z.val g - z.val g)
    calc
      _ = (z.val g + g • z.val (conjugateArgument N g.val n)) - z.val g := by abel
      _ = _ := by rw [h]; abel
  let q := QuotientAddGroup.mk' (coboundary N A).range
  change q (conjugateCocycle N g.val z) = q z
  have zero : q (coboundary N A (z.val g)) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  rw [cob,map_add,zero,add_zero]

/-- On the splitting field the cohomology action factors through the finite
Galois quotient, so fixedness can be tested using one lift per coset. -/
def quotientConjugation : (G ⧸ N) →* AddMonoid.End (continuousHOne N A) :=
  QuotientGroup.lift N (conjugationEnd N) (by
    intro g hg
    apply AddMonoidHom.ext
    exact inner_conjugateHOne N ⟨g,hg⟩)

theorem mem_invariantHOne_iff_quotient (x : continuousHOne N A) :
    x ∈ invariantHOne N ↔ ∀ q : G ⧸ N, quotientConjugation N q x = x := by
  constructor
  · intro hx q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
    exact sub_eq_zero.mp (AddSubgroup.mem_iInf.mp hx g)
  · intro hx
    apply AddSubgroup.mem_iInf.mpr
    intro g
    exact sub_eq_zero.mpr (hx (QuotientGroup.mk' N g))

end
end Fpt.Kummer

namespace Fpt.MilneConstant
open Fpt.CharThree Fpt.Kummer AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem primaryRestriction_range_le_invariant {k : Type} [Field k] [CharP k 3]
    (a b : RatFunc k)
    (L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k))) :
    (primaryRestriction a b L).range ≤ invariantHOne
      (G := Gal(SeparableClosure (RatFunc k)/RatFunc k))
      (A := Fpt.EllipticGalois.Points (shortModel a b) (SeparableClosure (RatFunc k))) L.fixingSubgroup := by
  intro y hy
  obtain ⟨x,hx⟩ := hy
  have fixed := restrict_mem_invariantHOne
    (G := Gal(SeparableClosure (RatFunc k)/RatFunc k))
    (A := Fpt.EllipticGalois.Points (shortModel a b) (SeparableClosure (RatFunc k)))
    L.fixingSubgroup x.1.1
  exact hx ▸ fixed

end
end Fpt.MilneConstant
