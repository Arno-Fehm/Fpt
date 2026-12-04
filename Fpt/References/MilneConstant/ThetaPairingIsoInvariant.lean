import Fpt.References.MilneConstant.ThetaTensorPairing
import Fpt.References.MilneConstant.TateThetaAdicPairing

/-! The finite and integral pairings depend only on the line bundle's isomorphism class. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AddCommGroup
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
noncomputable section
universe u
variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) {L M : A.left.Modules}
variable [L.IsInvertible] [M.IsInvertible] (e : L ≅ M)

private def isoPairingPower : ∀ m : ℕ, L.tensorPow m ≅ M.tensorPow m
  | 0 => Iso.refl _
  | m + 1 => e ⊗ᵢ isoPairingPower m

include e in
theorem thetaPairing_iso (m : ℕ) (kill : ∀ x : H, x.val ^ m = 1) (x y : H) :
    thetaPairing H M m kill x y = thetaPairing H L m kill x y := by
  obtain ⟨a,ha⟩ := thetaProjection_surjective H L m kill x
  obtain ⟨b,hb⟩ := thetaProjection_surjective H L m kill y
  let a' := thetaIsoLift H _ _ (isoPairingPower e m) a
  let b' := thetaIsoLift H _ _ (isoPairingPower e m) b
  have hx : thetaProjection H _ a' = x := ha
  have hy : thetaProjection H _ b' = y := hb
  calc
    _ = thetaCommutator H _ a' b' := hx ▸ hy ▸ thetaPairing_projection H M m kill a' b'
    _ = thetaCommutator H _ a b := thetaIsoLift_commutator H _ _ (isoPairingPower e m) a b
    _ = _ := ha ▸ hb ▸ (thetaPairing_projection H L m kill a b).symm

include e in
theorem thetaTatePairing_iso (hl : Nonempty (overPullback ι[A] L ≅ L))
    (hm : Nonempty (overPullback ι[A] M ≅ M))
    (x y : tateModule 2 (Additive (𝟙_ (Over (Spec (.of k))) ⟶ A))) :
    thetaTatePairing A M hm x y = thetaTatePairing A L hl x y := by
  apply Subtype.ext
  funext n
  apply Additive.toMul.injective
  exact thetaPairing_iso (thetaTorsion A (2^n)) e (2^n) (fun u => u.property)
    (thetaAtLevel A n (2^n) rfl (tateLevel 2 x n))
    (thetaAtLevel A n (2^n) rfl (tateLevel 2 y n))
end
end Fpt.MilneConstant
