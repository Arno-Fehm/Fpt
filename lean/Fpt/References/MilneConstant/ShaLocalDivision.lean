import Fpt.References.MilneGoodReduction.InertiaHalves
import Fpt.Section03.CharThree.UnramifiedHalves
import Fpt.References.MilneConstant.ConstantLocalKernel

/-! Inertia and division points on the constant elliptic curve over a ramified local field. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.MilneGoodReduction Fpt.LocalRamification Fpt.EllipticGalois Fpt.Kummer
attribute [local instance] Classical.decEq

section Finite
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharP L 3] [DecidableEq L]
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) [IsDiscreteValuationRing v.integer]
  (hv : ∀ (σ : Gal(L/K)) (x : L), v (σ x) = v x)

/-- In the constant model `y² = x³ - x`, an inertia element fixes a point as soon
as it fixes a power-of-two multiple of that point. -/
theorem finiteInertia_fixes_division (σ : inertia v hv) (n : ℕ)
    (Q : Points (constantModel K) L) (hQ : σ.1 • ((2:ℕ)^n • Q) = (2:ℕ)^n • Q) :
    σ.1 • Q = Q := by
  have : ((constantModel K).baseChange L).HasGoodReduction v.integer := by
    rw [show (constantModel K).baseChange L = shortModel 1 0 by
      simp [WeierstrassCurve.baseChange, constantModel, shortModel_map]]
    exact short_goodReduction v (map_one _) (by simp)
  induction n generalizing Q with
  | zero => simpa using hQ
  | succ n ih =>
    apply inertia_fixes_half v hv (constantModel K) σ Q
    apply ih
    simpa only [pow_succ, mul_smul] using hQ

end Finite

section Absolute
variable {K S : Type} [Field K] [Field S] [Algebra K S] [IsGalois K S] [dS : DecidableEq S]

/-- A division point is fixed if the assertion holds at every finite Galois field of
definition, with the original absolute automorphism restricted to that field. -/
theorem fixes_division_of_finite_fields (W : WeierstrassCurve K) (σ : Gal(S/K)) (n : ℕ)
    (finiteLevel : ∀ (M : FiniteGaloisIntermediateField K S) (q : Points W M),
      σ.restrictNormal M • ((2:ℕ)^n • q) = (2:ℕ)^n • q → σ.restrictNormal M • q = q)
    (Q : Points W S) (hQ : σ • ((2:ℕ)^n • Q) = (2:ℕ)^n • Q) : σ • Q = Q := by
  have eqDec : dS = Classical.decEq S := Subsingleton.elim _ _
  subst dS
  obtain ⟨M, hM⟩ := finite_point_field (fun _ : Unit => W) (fun _ => Q)
  obtain ⟨q, hq⟩ := hM ()
  have multiple : extendFinitePoint W M ((2:ℕ)^n • q) = (2:ℕ)^n • Q := by rw [map_nsmul, hq]
  have fixed : σ.restrictNormal M • ((2:ℕ)^n • q) = (2:ℕ)^n • q :=
    extendFinitePoint_injective W M ((extendFinitePoint_smul W M σ _).trans
      ((congrArg (σ • ·) multiple).trans (hQ.trans multiple.symm)))
  exact (congrArg (σ • ·) hq).symm.trans ((extendFinitePoint_smul W M σ q).symm.trans
    ((congrArg (extendFinitePoint W M) (finiteLevel M q fixed)).trans hq))

end Absolute

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]

/-- For a locally soluble torsion cocycle, fixing the geometric divisions of rational
points suffices to make the cocycle vanish on the given automorphism itself. -/
theorem local_coboundary_vanishes_on_division_inertia (s : G) (n : ℕ) (z : cocycles G A)
    (tors : (2:ℕ)^n • z = 0) (boundary : z ∈ (coboundary G A).range)
    (fix : ∀ Q : A, s • ((2:ℕ)^n • Q) = (2:ℕ)^n • Q → s • Q = Q) : z.1 s = 0 := by
  obtain ⟨P, hp⟩ := boundary
  have rat : (2:ℕ)^n • P ∈ (coboundary G A).ker := by
    change (coboundary G A) ((2:ℕ)^n • P) = 0
    rw [map_nsmul, hp, tors]
  have fixed := fix P ((fixed_iff G A _).mp rat s)
  rw [← hp]
  exact sub_eq_zero.mpr fixed

end
end Fpt.MilneConstant.ShaTate
