import Fpt.References.MilneTate.LocalHilbertStageBoundaries
import Nyll.GaloisCohomology.Kummer.FiniteGaloisTowerUnitsH2

/-! The finite relative Brauer groups inject into the continuous Brauer
group, compatibly with Nyll's ordinary finite-tower inflation. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting ClassFieldTower.Cohomology
noncomputable section
variable {K : Type} [Field K]
local notation "Ks" => SeparableClosure K

theorem inflate_injective (E : Stage K) : Function.Injective (inflate E) := by
  intro z w he
  apply Subtype.ext
  funext p
  obtain ⟨g,hg⟩ := res_surjective E p.1
  obtain ⟨h,hh⟩ := res_surjective E p.2
  apply embed_injective E
  have et := congrArg (fun t : twoCocycles Gal(Ks/K) (Brauer.Scalars K) => t.val (g,h)) he
  simpa only [inflate_apply,hg,hh,Prod.mk.eta] using et

structure Transition (E J : Stage K) where
  onCocycles : finiteCocycles E →+ finiteCocycles J
  onClasses : finiteHTwo E →+ finiteHTwo J
  injective : Function.Injective onClasses
  project_natural (z : finiteCocycles E) : onClasses (project E z) = project J (onCocycles z)
  inflate_natural (z : finiteCocycles E) : inflate J (onCocycles z) = inflate E z

def transition {E J : Stage K} (h : E ≤ J) : Transition E J := by
  letI : Algebra E J := (IntermediateField.inclusion h).toAlgebra
  letI : IsScalarTower K E J := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower E J Ks := IsScalarTower.of_algebraMap_eq' rfl
  let r : Gal(J/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  let φ := finiteGaloisTowerUnitsInflationRepHom K E J
  refine {
    onCocycles := (groupCohomology.mapCocycles₂ r φ).hom.toAddMonoidHom
    onClasses := (finiteGaloisTowerUnitsH2Inflation K E J).hom.toAddMonoidHom
    injective := finiteGaloisTowerUnitsH2Inflation_injective K E J
    project_natural := fun z => congrArg (fun f => f.hom z) (groupCohomology.H2π_comp_map r φ)
    inflate_natural := ?_ }
  intro z
  apply Subtype.ext
  apply ContinuousMap.ext
  rintro ⟨σ,τ⟩
  have restrict (s : Gal(Ks/K)) : r (res J s) = res E s :=
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E J s).symm
  change embed E (z.val (r (res J σ),r (res J τ))) = embed E (z.val (res E σ,res E τ))
  rw [restrict,restrict]

theorem inflation_injective (E : Stage K) : Function.Injective (inflation E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := project_surjective E x
  obtain ⟨J,hle,f,hf⟩ := (inflated_class_zero_iff_finite_boundary E z).mp hx
  let T := transition hle
  have eq := inflate_injective J ((T.inflate_natural z).trans hf.symm)
  apply T.injective
  rw [map_zero,T.project_natural,eq,project_finiteBoundary]

end
end Fpt.MilneTate.BrauerStage
