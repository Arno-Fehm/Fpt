import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Unit square classes over a Henselian local ring of odd residue
characteristic. Lifting a square root of the residue gives injectivity
on square classes. Compare Michael Stoll, EllipticCurves/Mathlib/FormalGroup. -/

namespace Fpt.MilneLocalEuler
noncomputable section
open IsLocalRing Polynomial

abbrev modSquares (G : Type*) [CommGroup G] := G ⧸ (powMonoidHom 2 : G →* G).range
abbrev squareClasses (F : Type*) [Field F] := modSquares Fˣ

variable {A : Type*} [CommRing A] [IsLocalRing A]

private def residueUnits : Aˣ →* (ResidueField A)ˣ := Units.map (residue A)

private theorem residueUnits_surjective : Function.Surjective (residueUnits (A := A)) := by
  intro y
  obtain ⟨x,hx⟩ := residue_surjective (y : ResidueField A)
  have h : IsUnit x := isUnit_of_map_unit (residue A) x (hx ▸ y.isUnit)
  exact ⟨h.unit, Units.ext (by simpa [residueUnits] using hx)⟩

private theorem lift_square_unit [HenselianRing A (maximalIdeal A)]
    (h₂ : IsUnit (2 : ResidueField A)) (u : Aˣ) (z : (ResidueField A)ˣ)
    (hz : z ^ 2 = residueUnits u) : ∃ t : Aˣ, t ^ 2 = u := by
  obtain ⟨r,hr⟩ := residue_surjective (z : ResidueField A)
  let f : A[X] := X ^ 2 - C (u : A)
  have hres : f.eval r ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff]
    have h := congrArg Units.val hz
    simpa [f,hr,residueUnits,sub_eq_zero] using h
  have hd : IsUnit (Ideal.Quotient.mk (maximalIdeal A) (f.derivative.eval r)) := by
    change IsUnit (residue A (f.derivative.eval r))
    simpa only [f,derivative_sub,derivative_X_sq,derivative_C,sub_zero,eval_mul,
      eval_C,eval_X,eval_ofNat,map_mul,map_ofNat,hr] using h₂.mul z.isUnit
  obtain ⟨t,ht,_⟩ := HenselianRing.is_henselian f (monic_X_pow_sub_C _ (by decide)) r hres hd
  have ht' : t ^ 2 = (u : A) := by simpa [f,IsRoot,sub_eq_zero] using ht
  have hu : IsUnit t := isUnit_of_mul_isUnit_left (show IsUnit (t * t) by
    rw [← pow_two,ht']; exact u.isUnit)
  exact ⟨hu.unit,Units.ext (by simpa using ht')⟩

/-- Reduction on units identifies the two square-class groups. -/
def unitSquareEquiv [HenselianRing A (maximalIdeal A)] (h₂ : IsUnit (2 : ResidueField A)) :
    modSquares Aˣ ≃* squareClasses (ResidueField A) := by
  let f := (QuotientGroup.mk' (powMonoidHom 2 : (ResidueField A)ˣ →* _).range).comp residueUnits
  apply QuotientGroup.liftEquiv (φ := f) _ ((QuotientGroup.mk'_surjective _).comp residueUnits_surjective)
  ext u
  change (∃ t : Aˣ, t ^ 2 = u) ↔ (QuotientGroup.mk (residueUnits u) : squareClasses (ResidueField A)) = 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨fun ⟨t,ht⟩ => ⟨residueUnits t, (map_pow residueUnits t 2).symm.trans (congrArg residueUnits ht)⟩,
    fun ⟨z,hz⟩ => lift_square_unit h₂ u z hz⟩

/-- There are two square classes in the multiplicative group of a finite field
of odd characteristic. -/
theorem card_squareClasses_residue (F : Type*) [Field F] [Finite F] (h₂ : ringChar F ≠ 2) :
    Nat.card (squareClasses F) = 2 := by
  let : Fintype F := Fintype.ofFinite F
  have hodd := FiniteField.odd_card_of_char_ne_two h₂
  have hp := Fintype.card_pos (α := F)
  rw [← Subgroup.index, IsCyclic.index_powMonoidHom_range, Nat.card_units,
    Nat.card_eq_fintype_card, Nat.gcd_eq_right (by omega)]

end
end Fpt.MilneLocalEuler
