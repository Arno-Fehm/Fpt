import Fpt.References.MilneTate.BrauerLocal.Carry
import Fpt.References.MilneTate.BrauerLocal.TauComparison
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Cyclic

/-! Brauer classes of finite-order characters and their localization. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.PoonenStoll Fpt.MilneTate.BrauerStage
open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
noncomputable section

def characterClass (K : Type) [Field K]
    (χ : Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) (a : Kˣ) : Brauer.Group K :=
  (tauBrauerEquiv K).symm (unitsRepH2Equiv K
    (characterCarryCocycle χ hχ (baseUnitsEquivInvariants K (.ofMul a)) : H2 _ _))

theorem characterClass_zsmul (K : Type) [Field K]
    (χ : Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) (m : ℤ)
    (hm : IsOpen ((m • χ).ker : Set (Additive (AbsoluteGaloisGroup K)))) (a : Kˣ) :
    characterClass K (m • χ) hm a = m • characterClass K χ hχ a := by
  simp only [characterClass, characterCarryCocycle_zsmul_character hχ m, map_zsmul]

/-- Fpt's finite carry and the absolute character carry have the same
orientation for any generator and its corresponding generator character. -/
theorem inflation_cyclicClassAdd_eq_characterClass {K : Type} [Field K]
    (E : Stage K) [IsCyclic Gal(E/K)] (g : Gal(E/K))
    (hg : ∀ s : Gal(E/K), s ∈ Subgroup.zpowers g)
    (χ : Additive Gal(E/K) →+ AddCircle (1 : ℚ))
    (hχ : χ (.ofMul g) = ((1 / Module.finrank K E : ℚ) : AddCircle (1 : ℚ))) (a : Kˣ) :
    inflation E (cyclicClassAdd E g hg (.ofMul a)) =
      characterClass K (χ.comp (AlgEquiv.restrictNormalHom (K₁ := SeparableClosure K) E.toIntermediateField).toAdditive)
        (E.toIntermediateField.isOpen_ker_comp_restrictNormalHom χ) a := by
  apply (tauBrauerEquiv K).injective
  rw [tauBrauerEquiv_inflation, characterClass, AddEquiv.apply_symm_apply]
  exact (congrArg (relBrInfl K E E.val) (cyclicClassAdd_eq_tau E g hg a)).trans
    (relBrInfl_cyclicClass E.toIntermediateField hg hχ a)

end
end Fpt.MilneTate.BrauerLocal
