import Fpt.References.MilneLocalEuler.SquareClassesGroup
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Valuation.Integers

/-! The two unit classes and the parity of the valuation give the four
square classes of a nonarchimedean local field of odd residue characteristic. -/

namespace Fpt.MilneLocalEuler
noncomputable section
open ValuativeRel IsLocalRing
open scoped WithZero

variable (F : Type*) [Field F] [ValuativeRel F] [UniformSpace F] [IsUniformAddGroup F]
  [IsNonarchimedeanLocalField F]

private def orderHom : Fˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).toMonoidHom.comp
      (valuation F).toMonoidHom))

private theorem orderHom_spec (x : Fˣ) :
    ((orderHom F x : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F (x : F)) :=
  WithZero.coe_unitsWithZeroEquiv_eq_units_val _

private theorem orderHom_one_iff (x : Fˣ) : orderHom F x = 1 ↔ valuation F (x : F) = 1 := by
  have ho := orderHom_spec F x
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  change ((orderHom F x : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = e (valuation F (x : F)) at ho
  constructor
  · intro hx
    apply e.injective
    exact ho.symm.trans (by rw [hx]; exact e.map_one.symm)
  · intro hx
    apply WithZero.coe_inj.mp
    exact ho.trans (by rw [hx]; exact e.map_one)

/-- In a nonarchimedean local field of odd residue characteristic every
nonzero element is determined up to squares by its unit class and parity. -/
theorem card_squareClasses_localField (h₂ : ringChar 𝓀[F] ≠ 2) : Nat.card (squareClasses F) = 4 := by
  let v := valuation F
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  let i : (𝒪[F])ˣ →* Fˣ := Units.map (𝒪[F]).subtype
  have vi (u : (𝒪[F])ˣ) : orderHom F (i u) = 1 :=
    (orderHom_one_iff F _).mpr ((Valuation.integer.integers v).one_of_isUnit u.isUnit)
  have hi : Function.Injective i := Units.map_injective Subtype.val_injective
  have units (x : Fˣ) (hx : orderHom F x = 1) : x ∈ i.range := by
    have h := (orderHom_one_iff F x).mp hx
    let a : 𝒪[F] := ⟨x,h.le⟩
    have ha : IsUnit a := (Valuation.integer.integers v).isUnit_of_one' h
    exact ⟨ha.unit,Units.ext (congrArg Subtype.val ha.unit_spec)⟩
  obtain ⟨p,hp⟩ := valuation_surjective (e.symm (WithZero.exp (1 : ℤ)))
  have hn : p ≠ 0 := by
    intro hp₀
    rw [hp₀,map_zero] at hp
    have he := congrArg e hp
    rw [map_zero,e.apply_symm_apply] at he
    exact WithZero.exp_ne_zero he.symm
  let π := Units.mk0 p hn
  have hπ : orderHom F π = Multiplicative.ofAdd 1 := by
    apply WithZero.coe_inj.mp
    rw [orderHom_spec]
    change e (valuation F p) = WithZero.exp (1 : ℤ)
    rw [hp,e.apply_symm_apply]
  have hnonzero : (2 : 𝓀[F]) ≠ 0 := by
    intro h
    exact h₂ (CharP.ringChar_of_prime_eq_zero Nat.prime_two h)
  rw [card_modSquares_split i (orderHom F) π vi hi units hπ,
    Nat.card_congr (unitSquareEquiv (isUnit_iff_ne_zero.mpr hnonzero)).toEquiv,
    card_squareClasses_residue _ h₂]

end
end Fpt.MilneLocalEuler
