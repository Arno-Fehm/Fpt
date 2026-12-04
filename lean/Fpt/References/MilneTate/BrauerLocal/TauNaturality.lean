import Fpt.References.MilneTate.BrauerLocal.TauCocycleClass
import Fpt.References.MilneTate.BrauerLocal.TauCharacter
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange

/-! The finite-layer comparison commutes with restriction along a field
embedding. In particular it uses the same localization as the Tate system. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.MilneTate.BrauerStage
open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
noncomputable section

theorem tauBrauerEquiv_restrictionWith {K L : Type} [Field K] [Field L] [Algebra K L]
    (j : SeparableClosure K →ₐ[K] SeparableClosure L) (x : Brauer.Group K) :
    tauBrauerEquiv L (Brauer.restrictionWith j x) = brBaseChange K L (tauBrauerEquiv K x) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [Brauer.restrictionWith, mapHTwo_mk, tauBrauerEquiv_mk, tauBrauerEquiv_mk,
    brBaseChange_apply K L j, AddEquiv.symm_apply_apply]
  apply congrArg (unitsRepH2Equiv L)
  change H2pi _ _ _ = H2pi _ _ (cocyclesMap2 _ _ _ _ (absoluteGaloisGroupMap j)
    (unitsCoeffBaseChange j) continuous_of_discreteTopology (unitsCoeffBaseChange_smul j) (tauScalarCocycle z))
  apply congrArg (H2pi _ _)
  apply Subtype.ext
  funext ⟨g, h⟩
  change Brauer.mapScalars j (z.val (Brauer.restrictAut j g, Brauer.restrictAut j h)) =
    unitsCoeffBaseChange j (z.val (absoluteGaloisGroupMap j g, absoluteGaloisGroupMap j h))
  have hr (σ : AbsoluteGaloisGroup L) : absoluteGaloisGroupMap j σ = Brauer.restrictAut j σ := by
    apply (absoluteGaloisGroupMap_eq_iff j).2
    letI := j.toAlgebra
    intro a
    exact (Fpt.Kummer.restrictGalois_apply K L (SeparableClosure K) (SeparableClosure L) σ a).symm
  rw [hr, hr]
  rfl

theorem characterClass_restrictionWith {K L : Type} [Field K] [Field L] [Algebra K L]
    (j : SeparableClosure K →ₐ[K] SeparableClosure L)
    (χ : Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) (a : Kˣ) :
    Brauer.restrictionWith j (characterClass K χ hχ a) =
      characterClass L (χ.comp (absoluteGaloisGroupMap j : AbsoluteGaloisGroup L →* _).toAdditive)
        (by rw [← AddMonoidHom.comap_ker, AddSubgroup.coe_comap]
            exact hχ.preimage (continuous_ofMul.comp ((absoluteGaloisGroupMap j).continuous.comp continuous_toMul)))
        (Units.map (algebraMap K L) a) := by
  apply (tauBrauerEquiv L).injective
  rw [tauBrauerEquiv_restrictionWith, characterClass, characterClass,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact brBaseChange_characterCarryCocycle K L j χ hχ a

end
end Fpt.MilneTate.BrauerLocal
