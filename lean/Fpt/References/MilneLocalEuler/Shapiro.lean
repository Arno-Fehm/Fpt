import Fpt.References.MilneLocalEuler.ShapiroOrbit
import Mathlib.SetTheory.Cardinal.Finite

/-! Continuous H¹ of a permutation module is the product over its orbits
of the continuous quadratic characters of the corresponding stabilizers.
At degree one this follows by restricting cocycles and coboundaries
coordinatewise to the distinct orbits. -/

namespace Fpt.MilneLocalEuler.Shapiro
open Fpt.Kummer MulAction
noncomputable section

variable (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]

local notation "Ω" => orbitRel.Quotient G X

instance orbit_continuousSMul (i : Ω) : ContinuousSMul G i.orbit :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- Restriction to every orbit, and assembly of a family of functions. -/
def splitFunctions : Functions X ≃+ ((i : Ω) → Functions i.orbit) where
  toFun f i x := f x.val
  invFun v x := let p := selfEquivSigmaOrbits' G X x; v p.1 p.2
  left_inv f := rfl
  right_inv v := by
    funext i x
    exact congrArg (fun p : (Σ j : Ω, j.orbit) => v p.1 p.2)
      ((selfEquivSigmaOrbits' G X).apply_symm_apply ⟨i,x⟩)
  map_add' _ _ := rfl

private def orbitCocycles (i : Ω) : cocycles G (Functions X) →+ cocycles G (Functions i.orbit) where
  toFun c := ⟨fun g => splitFunctions G X (c.val g) i, by
    apply continuous_pi
    intro x
    exact (continuous_apply x.val).comp c.property.1, by
    intro g h
    exact funext fun x => congrFun (c.property.2 g h) x.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem restrict_coboundary (i : Ω) (b : Functions X) :
    orbitCocycles G X i (coboundary G (Functions X) b) =
      coboundary G (Functions i.orbit) (splitFunctions G X b i) := rfl

private def orbitClass (i : Ω) : continuousHOne G (Functions X) →+ continuousHOne G (Functions i.orbit) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (orbitCocycles G X i)) (by
    rintro _ ⟨b,rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,(restrict_coboundary G X i b).symm⟩)

private def assembleCocycles (v : (i : Ω) → cocycles G (Functions i.orbit)) :
    cocycles G (Functions X) :=
  ⟨fun g => (splitFunctions G X).symm (fun i => (v i).val g), by
    apply continuous_pi
    intro x
    let p := selfEquivSigmaOrbits' G X x
    exact (continuous_apply p.2).comp (v p.1).property.1, by
    intro g h
    apply (splitFunctions G X).injective
    rw [AddEquiv.apply_symm_apply, map_add, AddEquiv.apply_symm_apply]
    funext i x
    have he (f : (i : Ω) → Functions i.orbit) :
        splitFunctions G X (g • (splitFunctions G X).symm f) i x = (g • f i) x := by
      exact congrFun (congrFun ((splitFunctions G X).apply_symm_apply f) i) (g⁻¹ • x)
    exact (congrFun ((v i).property.2 g h) x).trans
      (congrArg ((v i).val g x + ·) (he (fun j => (v j).val h)).symm)⟩

private theorem orbitCocycles_assemble (v : (i : Ω) → cocycles G (Functions i.orbit)) (i : Ω) :
    orbitCocycles G X i (assembleCocycles G X v) = v i := by
  apply Subtype.ext
  funext g
  exact congrFun ((splitFunctions G X).apply_symm_apply (fun j => (v j).val g)) i

/-- Splitting H¹ coordinatewise over the orbit decomposition. -/
def splitHOne : continuousHOne G (Functions X) ≃+ ((i : Ω) → continuousHOne G (Functions i.orbit)) :=
  AddEquiv.ofBijective (AddMonoidHom.pi (orbitClass G X)) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions X)).range z
      have h (i : Ω) : ∃ b, coboundary G (Functions i.orbit) b = orbitCocycles G X i c :=
        (QuotientAddGroup.eq_zero_iff _).mp (congrFun hz i)
      let b := (splitFunctions G X).symm (fun i => (h i).choose)
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨b,Subtype.ext (funext fun g => (splitFunctions G X).injective (funext fun i => ?_))⟩
      have hb : splitFunctions G X b i = (h i).choose :=
        congrFun ((splitFunctions G X).apply_symm_apply (fun j => (h j).choose)) i
      have e := (restrict_coboundary G X i b).trans
        ((congrArg (coboundary G (Functions i.orbit)) hb).trans (h i).choose_spec)
      exact congrArg (fun v : cocycles G (Functions i.orbit) => v.val g) e
    · intro v
      let c (i : Ω) := (QuotientAddGroup.mk'_surjective (coboundary G (Functions i.orbit)).range (v i)).choose
      refine ⟨QuotientAddGroup.mk' _ (assembleCocycles G X c), funext fun i => ?_⟩
      change QuotientAddGroup.mk' _ (orbitCocycles G X i (assembleCocycles G X c)) = v i
      rw [orbitCocycles_assemble]
      exact (QuotientAddGroup.mk'_surjective _ (v i)).choose_spec)

private def representative (i : Ω) : i.orbit := ⟨i.out,orbitRel.Quotient.mem_orbit.mpr i.out_eq'⟩

private theorem stabilizer_representative (i : Ω) :
    stabilizer G (representative G X i) = stabilizer G i.out := by
  ext g
  exact ⟨fun h => congrArg Subtype.val (show g • representative G X i = _ from h),
    fun h => Subtype.ext (show g • i.out = i.out from h)⟩

/-- Shapiro's character group at one orbit, with the stabilizer formed
in the original G-set. -/
def componentEquiv (i : Ω) : continuousHOne G (Functions i.orbit) ≃+ Character (stabilizer G i.out) :=
  (transitiveEquiv (representative G X i)).trans <|
    (stabilizer_representative G X i) ▸ AddEquiv.refl _

/-- Continuous degree-one Shapiro, for a permutation action with any
number of orbits and the product topology on functions. -/
def orbitEquiv : continuousHOne G (Functions X) ≃+
    ((i : Ω) → Character (stabilizer G i.out)) :=
  (splitHOne G X).trans (AddEquiv.piCongrRight (componentEquiv G X))

/-- If each orbit contributes precisely `n` characters, the permutation
module contributes `n` raised to the number of orbits. -/
theorem card_hOne_of_character_cards [Finite X] (n : ℕ)
    (hf : ∀ i : Ω, Finite (Character (stabilizer G i.out)))
    (hc : ∀ i : Ω, Nat.card (Character (stabilizer G i.out)) = n) :
    Finite (continuousHOne G (Functions X)) ∧
      Nat.card (continuousHOne G (Functions X)) = n ^ Nat.card Ω := by
  classical
  letI : Fintype Ω := Fintype.ofFinite Ω
  letI (i : Ω) : Finite (Character (stabilizer G i.out)) := hf i
  refine ⟨Finite.of_injective _ (orbitEquiv G X).injective, ?_⟩
  rw [Nat.card_congr (orbitEquiv G X).toEquiv, Nat.card_pi]
  simp [hc]

end
end Fpt.MilneLocalEuler.Shapiro
