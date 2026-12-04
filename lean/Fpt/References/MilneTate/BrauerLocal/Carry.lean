import Fpt.References.MilneTate.LocalHilbertCyclic
import TauCeti.FieldTheory.GaloisCohomology.Cyclic

/-! The finite carry class used in Fpt is the ordinary even periodicity
class of the ground-field coefficient. This fixes the sign at Frobenius. -/
namespace Fpt.MilneTate.BrauerLocal
open CategoryTheory Fpt.MilneTate.BrauerStage ClassFieldTower.Cohomology
noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] (E : Stage K) [IsCyclic Gal(E/K)]
  (g : Gal(E/K)) (hg : ∀ s : Gal(E/K), s ∈ Subgroup.zpowers g)

theorem cyclicClassAdd_periodicity (a : Kˣ) :
    letI : CommGroup Gal(E/K) := IsCyclic.commGroup
    cyclicClassAdd E g hg (Additive.ofMul a) =
      Rep.FiniteCyclicGroup.groupCohomologyπEven (Rep.ofAlgebraAutOnUnits K E) g hg 2 (by decide)
        ⟨Rep.toAdditive.symm (Additive.ofMul (Units.map (algebraMap K E : K →* E) a)), by
          change (Rep.ofAlgebraAutOnUnits K E).ρ g _ - _ = 0
          apply sub_eq_zero.mpr
          apply Rep.toAdditive.injective
          exact Additive.toMul.injective (Units.ext (g.commutes _))⟩ := by
  letI : CommGroup Gal(E/K) := IsCyclic.commGroup
  let A := Rep.ofAlgebraAutOnUnits K E
  let T := Rep.trivial ℤ Gal(E/K) (Additive Kˣ)
  let φ : T ⟶ A := finiteGaloisBaseUnitsRepHom K E
  let a₀ : LinearMap.ker (Rep.applyAsHom T g - 𝟙 _).hom.toLinearMap :=
    ⟨Additive.ofMul a, sub_self _⟩
  let a₁ : LinearMap.ker (Rep.applyAsHom A g - 𝟙 _).hom.toLinearMap :=
    ⟨φ.hom a₀.1, by
      change A.ρ g (φ.hom a₀.1) - φ.hom a₀.1 = 0
      rw [← Rep.hom_comm_apply φ g a₀.1]
      exact sub_self _⟩
  have he : groupCohomology.mapCocycles₂ (MonoidHom.id Gal(E/K)) φ
      (finiteCyclicCarryTwoCocycle T g hg a₀) = finiteCyclicCarryTwoCocycle A g hg a₁ := by
    apply Subtype.ext
    funext p
    exact map_nsmul φ.hom _ _
  have eq := groupCohomology.H2π_comp_map_apply (MonoidHom.id Gal(E/K)) φ
    (finiteCyclicCarryTwoCocycle T g hg a₀)
  rw [he] at eq
  exact eq.trans (H2π_finiteCyclicCarryTwoCocycle A g hg a₁)

theorem cyclicClassAdd_eq_tau (a : Kˣ) :
    cyclicClassAdd E g hg (Additive.ofMul a) = TauCeti.cyclicClass hg (Additive.ofMul a) :=
  (cyclicClassAdd_periodicity E g hg a).trans (TauCeti.cyclicClass_apply hg a).symm

end
end Fpt.MilneTate.BrauerLocal
