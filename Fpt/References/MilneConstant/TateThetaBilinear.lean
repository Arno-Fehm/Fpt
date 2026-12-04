import Fpt.References.MilneConstant.TateThetaScalars

/-! Bilinearity of the finite theta commutator on torsion sections. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped commutatorElement

universe u
noncomputable section

variable {k : Type u} [Field k]
variable {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A))
variable (M : A.left.Modules) [M.IsInvertible]

omit [M.IsInvertible] in
private theorem theta_commutator_mem_ker (a b : ThetaGroup H M) :
    ⁅a, b⁆ ∈ (thetaProjection H M).ker := by
  change thetaProjection H M ⁅a, b⁆ = 1
  rw [map_commutatorElement]
  exact (Commute.all _ _).commutator_eq

private theorem theta_element_commutes_with_commutator (a b c : ThetaGroup H M) :
    Commute a ⁅b, c⁆ :=
  (thetaKernel_commutes H M ⟨⁅b, c⁆, theta_commutator_mem_ker H M b c⟩ a).symm

theorem thetaCommutator_mul_right (a b c : ThetaGroup H M) :
    thetaCommutator H M a (b * c) = thetaCommutator H M a b * thetaCommutator H M a c := by
  unfold thetaCommutator
  rw [← map_mul]
  apply congrArg (thetaScalarsEquiv H M).symm
  apply Subtype.ext
  change ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆
  rw [commutatorElement_mul_right_eq_mul_conj, _root_.mul_assoc ⁅a, b⁆ b ⁅a, c⁆,
    _root_.mul_assoc ⁅a, b⁆ (b * ⁅a, c⁆) b⁻¹,
    (theta_element_commutes_with_commutator H M b a c).eq,
    _root_.mul_assoc ⁅a, c⁆ b b⁻¹, mul_inv_cancel, _root_.mul_one]

theorem thetaCommutator_mul_left (a b c : ThetaGroup H M) :
    thetaCommutator H M (a * b) c = thetaCommutator H M a c * thetaCommutator H M b c := by
  unfold thetaCommutator
  rw [← map_mul]
  apply congrArg (thetaScalarsEquiv H M).symm
  apply Subtype.ext
  change ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆
  rw [commutatorElement_mul_left_eq_conj_mul,
    (theta_element_commutes_with_commutator H M a b c).eq,
    _root_.mul_assoc ⁅b, c⁆ a a⁻¹, mul_inv_cancel, _root_.mul_one,
    (theta_element_commutes_with_commutator H M ⁅a, c⁆ b c).symm.eq]

variable (m : ℕ) (htorsion : ∀ x : H, x.val ^ m = 1)

/-- The theta commutator, as a bilinear pairing on the torsion subgroup. -/
def thetaBilinear : H →* H →* kˣ where
  toFun x :=
    { toFun := thetaPairing H M m htorsion x
      map_one' := by
        obtain ⟨a, rfl⟩ := thetaProjection_surjective H M m htorsion x
        rw [← map_one (thetaProjection H (M.tensorPow m)), thetaPairing_projection]
        exact (thetaCommutator_eq_one_iff H (M.tensorPow m) a 1).2 (Commute.one_right a)
      map_mul' y z := by
        obtain ⟨a, rfl⟩ := thetaProjection_surjective H M m htorsion x
        obtain ⟨b, rfl⟩ := thetaProjection_surjective H M m htorsion y
        obtain ⟨c, rfl⟩ := thetaProjection_surjective H M m htorsion z
        rw [← map_mul, thetaPairing_projection, thetaPairing_projection, thetaPairing_projection]
        exact thetaCommutator_mul_right H (M.tensorPow m) a b c }
  map_one' := by
    apply MonoidHom.ext
    intro y
    obtain ⟨b, rfl⟩ := thetaProjection_surjective H M m htorsion y
    change thetaPairing H M m htorsion 1 (thetaProjection H (M.tensorPow m) b) = 1
    rw [← map_one (thetaProjection H (M.tensorPow m)), thetaPairing_projection]
    exact (thetaCommutator_eq_one_iff H (M.tensorPow m) 1 b).2 (Commute.one_left b)
  map_mul' x y := by
    apply MonoidHom.ext
    intro z
    change thetaPairing H M m htorsion (x * y) z =
      thetaPairing H M m htorsion x z * thetaPairing H M m htorsion y z
    obtain ⟨a, rfl⟩ := thetaProjection_surjective H M m htorsion x
    obtain ⟨b, rfl⟩ := thetaProjection_surjective H M m htorsion y
    obtain ⟨c, rfl⟩ := thetaProjection_surjective H M m htorsion z
    rw [← map_mul, thetaPairing_projection, thetaPairing_projection, thetaPairing_projection]
    exact thetaCommutator_mul_left H (M.tensorPow m) a b c

@[simp] theorem thetaBilinear_self (x : H) : thetaBilinear H M m htorsion x x = 1 := by
  obtain ⟨a, rfl⟩ := thetaProjection_surjective H M m htorsion x
  change thetaPairing H M m htorsion _ _ = 1
  rw [thetaPairing_projection]
  exact (thetaCommutator_eq_one_iff H (M.tensorPow m) a a).2 (Commute.refl a)

/-- The finite theta pairing takes values in the `m`th roots of unity. -/
theorem thetaBilinear_pow_eq_one (x y : H) : thetaBilinear H M m htorsion x y ^ m = 1 := by
  have h : y ^ m = 1 := Subtype.ext (htorsion y)
  rw [← map_pow, h, map_one]

end
end Fpt.MilneConstant
