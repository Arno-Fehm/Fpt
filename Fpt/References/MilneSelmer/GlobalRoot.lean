import Fpt.References.MilneSelmer.GlobalRootClasses
import Fpt.References.MilneSelmer.GoodPlaces

/-! At a good place every conjugate of a square root attached to a Selmer
class is fixed by inertia, after transporting to the local separable closure. -/

namespace Fpt.MilneSelmer
noncomputable section
open Fpt.Kummer Fpt.CharThree Fpt.MilneLocalEuler Fpt.CompletedPlace Fpt.EllipticGalois MulAction
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {k : Type} [Field k] [CharP k 3]
variable {a b : RatFunc k} (ha : a ≠ 0)
local notation "S" => SeparableClosure (RatFunc k)
local notation "G" => Gal(SeparableClosure (RatFunc k)/RatFunc k)
local notation "W" => shortModel a b
local notation "V" => GeometricTwo (shortModel a b)

def globalRootClasses (c : selmerGroup a b ha) (x : NonzeroPoints V) : squareClasses (rootField W x) := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  exact ellipticRootClasses W c.val x

theorem globalRootClasses_injective : Function.Injective (globalRootClasses (b:=b) ha) := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  exact fun _ _ h => Subtype.ext (ellipticRootClasses_injective W h)

variable [Finite k]

include ha in
private theorem fixes_two_off_badPlaces (ν : FinitePlace k) (good : ν ∉ badPlaces a b)
    (g : absoluteInertia ν) (v : V) : placeRestriction ν g.val • v = v := by
  let P : Place k := some ν
  let j := inclusion P
  let : ((shortModel a b).map j).HasGoodReduction (integers (FieldAt P)) := good_off_badPlaces ha good
  apply fieldTwo_injective W j
  exact (fieldTwo_equivariant W j g.val v).trans (MilneGoodReduction.absoluteInertia_fixes_two ν _ g _)

/-- Inertia at a good place fixes all conjugates of every square root
representing a stabilizer square class of a Selmer element. -/
theorem selmer_fixes_conjugate_root (c : selmerGroup a b ha) (x : NonzeroPoints V)
    (u : (rootField W x)ˣ) (hu : QuotientGroup.mk u = globalRootClasses ha c x)
    (t : S) (ht : t^2 = (u.val : S)) (ν : FinitePlace k) (good : ν ∉ badPlaces a b)
    (σ : G) (g : absoluteInertia ν) : placeRestriction ν g.val (σ t) = σ t := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let e := hOneTwoEquivContinuous G (Points W S)
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective (coboundary G V).range (e c.val)
  have he : ellipticClass W z = c.val := e.injective ((classToContinuous W z).trans hz)
  have sel : ellipticClass W z ∈ selmerGroup a b ha := he ▸ c.property
  let i := placeRestriction ν g.val
  let τ := σ⁻¹ * i * σ
  have f (v : V) : i • v = v := fixes_two_off_badPlaces ha ν good g v
  have mem : τ ∈ stabilizer G x := by
    apply Subtype.ext
    change (σ⁻¹ * i * σ) • x.val = x.val
    rw [mul_smul,mul_smul,f,inv_smul_smul]
  have zi : z.val i = 0 := selmer_vanishes_off_badPlaces ha z sel ν good g
  have zτ : z.val τ = 0 := by
    simpa only [inv_inv,τ] using vanishes_conjugate z σ⁻¹ i zi f
  have h := elliptic_root_fixed_of_zero W z c.val hz.symm x u hu t ht ⟨τ,mem⟩ zτ
  have h' := congrArg σ h
  change σ (σ⁻¹ (placeRestriction ν g.val (σ t))) = σ t at h'
  simpa using h'

/-- The same assertion in any local closure embedding realizing the chosen
restriction homomorphism. -/
theorem selmer_fixes_embedded_root (c : selmerGroup a b ha) (x : NonzeroPoints V)
    (u : (rootField W x)ˣ) (hu : QuotientGroup.mk u = globalRootClasses ha c x)
    (t : S) (ht : t^2 = (u.val : S)) (ν : FinitePlace k) (good : ν ∉ badPlaces a b)
    (j : S →+* SeparableClosure (FieldAt (some ν : Place k)))
    (hj : ∀ g y, j (placeRestriction ν g y) = g (j y))
    (σ : G) (g : absoluteInertia ν) : g.val (j (σ t)) = j (σ t) :=
  (hj g.val (σ t)).symm.trans (congrArg j (selmer_fixes_conjugate_root ha c x u hu t ht ν good σ g))

/-- One square root works simultaneously for every good place and conjugate. -/
theorem exists_unramified_root (c : selmerGroup a b ha) (x : NonzeroPoints V)
    (u : (rootField W x)ˣ) (hu : QuotientGroup.mk u = globalRootClasses ha c x) :
    ∃ t : S, t^2 = (u.val : S) ∧ ∀ (ν : FinitePlace k), ν ∉ badPlaces a b →
      ∀ (σ : G) (g : absoluteInertia ν), placeRestriction ν g.val (σ t) = σ t := by
  let : NeZero (2:S) := ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩
  obtain ⟨t,ht⟩ := IsSepClosed.exists_pow_nat_eq (u.val : S) 2
  exact ⟨t,ht,selmer_fixes_conjugate_root ha c x u hu t ht⟩

end
end Fpt.MilneSelmer
