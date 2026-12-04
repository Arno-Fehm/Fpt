import Fpt.References.MilneConstant.TatePolarizedLattice
import Fpt.References.MilneConstant.TateCyclotomicRank

/-! Scalar coordinates on the cyclotomic line. Isotropy of the rational
form detects vanishing of the original pairing on the integral lattice. -/
namespace Fpt.MilneConstant
open AddCommGroup TatePolarizedLattice
open scoped TensorProduct
noncomputable section
set_option quotPrecheck false
variable {k G : Type*} [Field k] [CharP k 3] [IsAlgClosed k] [AddCommGroup G]
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "T" => tateModule 2 G
local notation "U" => tateModule 2 (Additive kˣ)
local notation "V" => Q ⊗[R] T

/-- Choose one generator of the cyclotomic Tate module. -/
def cyclotomicCoordinate (k : Type*) [Field k] [CharP k 3] [IsAlgClosed k] :
    tateModule 2 (Additive kˣ) ≃ₗ[R] R :=
  (tate_fieldUnits_rankOne k).some.trans (LinearEquiv.funUnique (Fin 1) R R)

def scalarTateForm (b : T →ₗ[R] T →ₗ[R] U) : LinearMap.BilinForm Q V :=
  LinearMap.BilinForm.baseChange Q (b.compr₂ (cyclotomicCoordinate k).toLinearMap)

theorem scalarTateForm_isAlt (b : T →ₗ[R] T →ₗ[R] U) (alt : ∀ t : T, b t t = 0) :
    (scalarTateForm (k := k) (G := G) b).IsAlt := by
  intro v
  obtain ⟨n,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul v
  simp [scalarTateForm, LinearMap.BilinForm.baseChange_tmul, alt]

theorem integral_pairing_eq_zero_of_scalar_isotropy (b : T →ₗ[R] T →ₗ[R] U) (W : Submodule Q V)
    (iso : ∀ x ∈ W, ∀ y ∈ W, scalarTateForm (k := k) (G := G) b x y = 0)
    {s t : T} (hs : s ∈ integralLattice W) (ht : t ∈ integralLattice W) : b s t = 0 := by
  have h := iso (1 ⊗ₜ[R] s) hs (1 ⊗ₜ[R] t) ht
  change ((cyclotomicCoordinate k) (b s t)) • ((1 : Q) * 1) = 0 at h
  rw [one_mul, ← Algebra.algebraMap_eq_smul_one] at h
  exact (cyclotomicCoordinate k).injective ((IsFractionRing.injective R Q) (h.trans (map_zero _).symm)
    |>.trans (map_zero _).symm)

end
end Fpt.MilneConstant
