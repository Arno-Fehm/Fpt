import Fpt.References.MilneGoodReduction.GoodReductionTorsion
import Fpt.Section03.General.FinitePointFields

/-! Inertia fixes all geometric halves of a rational point on an elliptic
curve with good reduction. We use a finite Galois field of definition of
the half and the actual absolute inertia subgroup of the completion. -/

namespace Fpt.MilneGoodReduction
open WeierstrassCurve Fpt.CompletedPlace Fpt.EllipticGalois Fpt.LocalRamification
open Fpt.EllipticReduction
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

section FiniteLevel
variable {K L : Type*} [Field K] [Field L] [CharP L 3] [DecidableEq L] [Algebra K L]
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) [IsDiscreteValuationRing v.integer]
  (hv : ∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x)

/-- An inertia automorphism that fixes twice a point fixes the point itself. -/
theorem inertia_fixes_half (W : WeierstrassCurve K) [(W.baseChange L).HasGoodReduction v.integer]
    (σ : inertia v hv) (Q : Points W L) (hQ : σ.val • (2 • Q) = 2 • Q) : σ.val • Q = Q := by
  let f : Points W L →+ ((W.baseChange L).reduction v.integer).toAffine.Point :=
    reductionHom v.integer (W.baseChange L)
  have h₂ : (2:ℕ) • (σ.val • Q-Q) = (0 : Points W L) := by
    rw [nsmul_sub, ← smul_comm σ.val (2 : ℕ), hQ, sub_self]
  have hr : f (σ.val • Q - Q) = 0 := by
    rw [map_sub, show f (σ.val • Q) = f Q from reduce_inertia v hv W σ Q, sub_self]
  exact sub_eq_zero.mp (reduction_kernel_two v (W.baseChange L) (σ.val • Q-Q) h₂ hr)

end FiniteLevel

section Descent
variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S] [dS : DecidableEq S]

private theorem fixes_half_of_finite_levels (W : WeierstrassCurve K) (σ : S ≃ₐ[K] S)
    (Q : Points W S) (hQ : σ • (2 • Q) = 2 • Q)
    (finiteLevel : ∀ (M : FiniteGaloisIntermediateField K S) (q : Points W M),
      σ.restrictNormal M • (2 • q) = 2 • q → σ.restrictNormal M • q = q) : σ • Q = Q := by
  have hd : dS = Classical.decEq S := Subsingleton.elim _ _
  subst dS
  obtain ⟨M, hM⟩ := finite_point_field (fun _ : Unit => W) (fun _ => Q)
  obtain ⟨q, hq⟩ := hM ()
  have twice : extendFinitePoint W M (2 • q) = 2 • Q :=
    ((extendFinitePoint W M).map_nsmul 2 q).trans (congrArg (fun P => (2 : ℕ) • P) hq)
  have hg : σ.restrictNormal M • (2 • q) = 2 • q :=
    extendFinitePoint_injective W M ((extendFinitePoint_smul W M σ (2 • q)).trans
      ((congrArg (σ • ·) twice).trans (hQ.trans twice.symm)))
  exact (congrArg (σ • ·) hq).symm.trans ((extendFinitePoint_smul W M σ q).symm.trans
    ((congrArg (extendFinitePoint W M) (finiteLevel M q hg)).trans hq))

end Descent

variable {k : Type} [Field k] [CharP k 3] [Finite k] (ν : FinitePlace k)
local notation "K" => FieldAt (some ν : Place k)
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)

/-- The point stabilizer statement at the absolute inertia group, using the
same finite-level valuations as in the definition of `absoluteInertia`. -/
theorem absoluteInertia_fixes_half (W : WeierstrassCurve K) [W.HasGoodReduction (integers K)]
    (Q : Points W Ks) (σ : absoluteInertia ν) (hQ : σ.val • (2 • Q) = 2 • Q) :
    σ.val • Q = Q := by
  letI : CharP K 3 := ((inclusion (some ν : Place k)).charP_iff_charP 3).mp inferInstance
  apply fixes_half_of_finite_levels W σ.val Q hQ
  intro M q hq
  letI : CharP M 3 := ((algebraMap K M).charP_iff_charP 3).mp inferInstance
  let w := levelVal ν M
  letI : (W.baseChange M).HasGoodReduction w.integer :=
    goodReduction_baseChange (Valued.v : Valuation K Γ) w
      (fun x hx => ((level_extends ν M x).1).mpr hx)
      (fun x hx => ((level_extends ν M x).2).mpr hx) W
  let g : inertia w (level_invariant ν M) := ⟨σ.val.restrictNormal M, inertia_at_level ν M σ.property⟩
  exact inertia_fixes_half w (level_invariant ν M) W g q hq

end
end Fpt.MilneGoodReduction
