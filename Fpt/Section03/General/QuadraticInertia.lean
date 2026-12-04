import Fpt.Section03.General.RamifiedQuadratic
import Fpt.Section03.General.InertiaReduction

/-! The quadratic model obtained from a uniformizer is totally ramified.
Its conjugation acts trivially on the full residue field and on every
special-fibre point at good reduction. -/
namespace Fpt.RamifiedQuadratic
noncomputable section
open CompletedPlace QuadraticAlgebra LocalRamification EllipticGalois IsLocalRing
attribute [local instance] Classical.decEq
variable {K : Type*} [Field K] {d : K}
local notation "L" => QuadraticAlgebra K d 0

/-- The conjugation of K[√d] as an automorphism over K. -/
def conjugation (d : K) : QuadraticAlgebra K d 0 ≃ₐ[K] QuadraticAlgebra K d 0 where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_mul' x y := (star_mul x y).trans (mul_comm _ _)
  commutes' x := by ext <;> simp

@[simp] theorem conjugation_apply (x : L) : conjugation d x=star x := rfl

variable [Fact (∀ r : K, r^2≠d+0*r)]

/-- An automorphism is determined by which square root of d it chooses. -/
theorem automorphism_eq (σ : L ≃ₐ[K] L) : σ=1 ∨ σ=conjugation d := by
  have hω : (ω:L)^2=algebraMap K L d := by
    rw [sq,omega_mul_omega_eq_algebraMap]
    simp
  have hs : (σ (ω:L))^2=(ω:L)^2 := by rw [←map_pow,hω,σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · left
    apply AlgEquiv.coe_toAlgHom_injective
    exact QuadraticAlgebra.algHom_ext h
  · right
    apply AlgEquiv.coe_toAlgHom_injective
    apply QuadraticAlgebra.algHom_ext
    change σ (ω:L)=star (ω:L)
    rw [h]
    ext <;> simp

variable (v : Valuation K Γ) (hd : v d=WithZero.exp (-1:ℤ))
local notation "𝒪L" => Valuation.integer (valuation v hd)

instance extensionDVR : IsDiscreteValuationRing 𝒪L := by
  let v' := valuation v hd
  have : v'.IsNontrivial := (Valuation.isNontrivial_iff_exists_lt_one _).mpr
    ⟨ω,by intro h; have he := value_omega v hd; rw [h,map_zero] at he; exact WithZero.exp_ne_zero he.symm,
      by change valuation v hd ω<1; rw [value_omega,WithZero.exp_lt_one_iff]; decide⟩
  exact inferInstanceAs (IsDiscreteValuationRing v'.valuationSubring)

theorem valuation_invariant (σ : L ≃ₐ[K] L) (x : L) : valuation v hd (σ x)=valuation v hd x := by
  rcases automorphism_eq σ with rfl|rfl
  · rfl
  · exact value_conjugate v hd x

/-- The inertia subgroup is the whole quadratic Galois group. -/
theorem mem_inertia (σ : L ≃ₐ[K] L) : σ∈inertia (valuation v hd) (valuation_invariant v hd) := by
  change residueAction (valuation v hd) (valuation_invariant v hd) σ=1
  ext z
  obtain ⟨x,rfl⟩ := residue_surjective (R:=𝒪L) z
  rw [residueAction_apply]
  apply (residueEquiv v hd).injective
  rw [residueEquiv_apply]
  change _=residueEquiv v hd (residue 𝒪L x)
  rw [residueEquiv_apply]
  rcases automorphism_eq σ with rfl|rfl
  · rfl
  · exact residueMap_conjugate v hd x

theorem reduction_conjugation (W : WeierstrassCurve K) [(W.baseChange L).HasGoodReduction 𝒪L]
    (P : Points W L) :
    Fpt.EllipticReduction.reductionHom 𝒪L (W.baseChange L) (conjugation d • P)=
      Fpt.EllipticReduction.reductionHom 𝒪L (W.baseChange L) P :=
  reduce_inertia (valuation v hd) (valuation_invariant v hd) W
    ⟨conjugation d,mem_inertia v hd _⟩ P

end
end Fpt.RamifiedQuadratic
