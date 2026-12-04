import Fpt.References.PoonenStoll.Connecting
import Fpt.Section03.CharThree.ArithmeticCohomology

/-! The finite-level Kummer boundary on the Weil–Châtelet group.
It measures divisibility in the full group of torsor classes. -/
namespace Fpt.MilneCasselsTate
open Fpt.PoonenStoll.Connecting Fpt.Kummer Fpt.EllipticGalois Fpt.CharThree
noncomputable section

section Kummer
variable (G A : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (m : ℕ)

theorem multiplication_equivariant (g : G) (a : A) :
    nsmulAddMonoidHom (α := A) m (g • a) = g • nsmulAddMonoidHom (α := A) m a := by
  change m • (g • a) = g • (m • a)
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, succ_nsmul, smul_add, ih]

/-- Continuous second cohomology with coefficients in the points killed by m.
Both cocycles and coboundaries use cochains with values in that kernel. -/
abbrev torsionHTwo := kernelHTwo (nsmulAddMonoidHom (α := A) m) (multiplication_equivariant G A m)

/-- The boundary of the multiplication-by-m exact sequence of discrete Galois modules. -/
def multiplicationBoundary (onto : Function.Surjective (nsmulAddMonoidHom (α := A) m)) :
    continuousHOne G A →+ torsionHTwo G A m :=
  connecting _ (multiplication_equivariant G A m) onto

theorem multiplicationBoundary_eq_zero_iff
    (onto : Function.Surjective (nsmulAddMonoidHom (α := A) m)) (x : continuousHOne G A) :
    multiplicationBoundary G A m onto x = 0 ↔ ∃ y : continuousHOne G A, m • y = x := by
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range x
    obtain ⟨w, hw⟩ := (connecting_eq_zero_iff _ (multiplication_equivariant G A m) onto z).mp hx
    refine ⟨QuotientAddGroup.mk' _ w, ?_⟩
    rw [← map_nsmul]
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext (funext hw))
  · rintro ⟨y,rfl⟩
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range y
    rw [←map_nsmul]
    exact (connecting_eq_zero_iff _ (multiplication_equivariant G A m) onto (m • w)).mpr
      ⟨w,fun _ => rfl⟩

/-- A surjective doubling map admits division by every power of two. -/
theorem twoPow_surjective {A : Type*} [AddCommGroup A]
    (two : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) (n : ℕ) :
    Function.Surjective (nsmulAddMonoidHom (α := A) (2^n)) := by
  induction n with
  | zero => intro a; exact ⟨a,by simp⟩
  | succ n ih =>
    intro a
    obtain ⟨b,hb⟩ := ih a
    obtain ⟨c,hc⟩ := two b
    exact ⟨c,by simpa only [nsmulAddMonoidHom_apply, pow_succ, mul_smul] using
      (congrArg (fun x : A => (2^n : ℕ) • x) hc).trans hb⟩
end Kummer

section Curve
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3] (a b : K) (ha : a ≠ 0) (n : ℕ)

/-- The Kummer obstruction of a torsor under the characteristic-three
short Weierstrass curve, in H²(K,E[2ⁿ]). -/
def kummerObstruction :
    continuousHOne Gal(SeparableClosure K/K) (Points (shortModel a b) (SeparableClosure K)) →+
      torsionHTwo Gal(SeparableClosure K/K) (Points (shortModel a b) (SeparableClosure K)) (2^n) :=
  multiplicationBoundary _ _ _ (twoPow_surjective (geometric_doubling a b ha) n)

/-- An arbitrary Weil–Châtelet class is divisible by 2ⁿ exactly when
its finite-level Kummer obstruction vanishes. -/
theorem kummerObstruction_eq_zero_iff
    (x : continuousHOne Gal(SeparableClosure K/K) (Points (shortModel a b) (SeparableClosure K))) :
    kummerObstruction a b ha n x = 0 ↔ ∃ y, (2^n : ℕ) • y = x :=
  multiplicationBoundary_eq_zero_iff _ _ _ _ x

end Curve
end
end Fpt.MilneCasselsTate
