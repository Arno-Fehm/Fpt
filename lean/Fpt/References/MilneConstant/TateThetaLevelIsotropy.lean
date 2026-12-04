import Fpt.References.MilneConstant.TateThetaAdicPairing
import Fpt.References.MilneConstant.TateThetaRestriction

/-! Isotropy of a finite theta pairing from lifts in an integral Tate subspace. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules AddCommGroup

universe u
noncomputable section
set_option quotPrecheck false

variable {k : Type u} [Field k] [Fact (Nat.Prime 2)]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
variable (L : A.left.Modules) [L.IsInvertible]

local notation "G" => (𝟙_ (Over (Spec (.of k))) ⟶ A)
local notation "T" => tateModule 2 (Additive G)

omit [Fact (Nat.Prime 2)] in
private theorem levelKilled (m : ℕ) (x : thetaTorsion A m) : x.val ^ m = 1 :=
  x.property

/-- If each point of a subgroup lifts to a set on which the integral theta
form vanishes, then the actual finite theta pairing on that subgroup is trivial. -/
theorem thetaPairing_trivial_of_tateLifts
    (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    (J : Subgroup G) (n : ℕ) (S : Set T)
    (lift : ∀ x : J, ∃ t ∈ S, (t.val n).toMul = x.val)
    (hiso : ∀ s ∈ S, ∀ t ∈ S, thetaTatePairing A L hsymm s t = 0) :
    ∃ ht : ∀ x : J, x.val ^ 2^n = 1, ∀ x y, thetaPairing J L (2^n) ht x y = 1 := by
  have ht (x : J) : x.val ^ 2^n = 1 := by
    obtain ⟨t, _, he⟩ := lift x
    have h := levelKilled A (2^n) (thetaAtLevel A n (2^n) rfl (tateLevel 2 t n))
    change (t.val n).toMul ^ 2^n = 1 at h
    exact he ▸ h
  refine ⟨ht, fun x y => ?_⟩
  let hJ : J ≤ thetaTorsion A (2^n) := fun z hz => ht ⟨z, hz⟩
  obtain ⟨s, hs, hxs⟩ := lift x
  obtain ⟨t, hSt, hyt⟩ := lift y
  have h := congrArg (fun z => (tateLevel 2 z n).val.toMul) (hiso s hs t hSt)
  rw [thetaTatePairing_level] at h
  have hx : thetaAtLevel A n (2^n) rfl (tateLevel 2 s n) =
      Subgroup.inclusion hJ x := Subtype.ext hxs
  have hy : thetaAtLevel A n (2^n) rfl (tateLevel 2 t n) =
      Subgroup.inclusion hJ y := Subtype.ext hyt
  change thetaPairing (thetaTorsion A (2^n)) L (2^n) (levelKilled A (2^n))
    (thetaAtLevel A n (2^n) rfl (tateLevel 2 s n))
    (thetaAtLevel A n (2^n) rfl (tateLevel 2 t n)) = 1 at h
  rw [hx, hy, thetaPairing_inclusion L hJ (2^n) ht (levelKilled A (2^n)) x y] at h
  exact h

end
end Fpt.MilneConstant
