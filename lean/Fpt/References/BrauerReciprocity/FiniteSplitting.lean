import Fpt.References.BrauerReciprocity.GaloisApproximation

/-! A finite-stage Brauer representative that vanishes on the subgroup
fixing a finite Galois field comes by inflation from that field. -/
namespace Fpt.BrauerReciprocity
open Fpt.MilneTate.BrauerStage Fpt.PoonenStoll ClassFieldTower.Cohomology IntermediateField
noncomputable section
variable {K : Type} [Field K]
local notation "S" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)

def VanishesOn (J : Stage K) (z : finiteCocycles J) (A : IntermediateField K S) : Prop :=
  ∀ g ∈ A.fixingSubgroup, ∀ h ∈ A.fixingSubgroup, (inflate J z).val (g,h) = 0

theorem vanishesOn_of_intersection (A B : IntermediateField K S) (J : Stage K) (z : finiteCocycles J)
    (hc : A ⊓ J.toIntermediateField ≤ B) (hz : VanishesOn J z A) : VanishesOn J z B := by
  intro g hg h hh
  obtain ⟨g',hg',eg⟩ := agree_on_stage_of_fixing A B J hc g hg
  obtain ⟨h',hh',eh⟩ := agree_on_stage_of_fixing A B J hc h hh
  simpa only [inflate_apply,eg,eh] using hz g' hg' h' hh'

private theorem lifts_fixing (C N : Stage K)
    [Algebra C N] [IsScalarTower K C N] [IsScalarTower C N S] (s : Gal(N/C)) :
    ∃ g ∈ C.toIntermediateField.fixingSubgroup, res N g = s.restrictScalars K := by
  let : IsGalois C N := IsGalois.tower_top_of_isGalois K C N
  obtain ⟨u,hu⟩ := AlgEquiv.restrictNormalHom_surjective S s
  refine ⟨u.restrictScalars K, (mem_fixingSubgroup_iff G).mpr (fun x hx => u.commutes (⟨x,hx⟩ : C)), ?_⟩
  apply AlgEquiv.ext
  intro x
  apply N.val.injective
  exact ((u.restrictScalars K).restrictNormal_commutes N x).trans
    ((u.restrictNormal_commutes N x).symm.trans (congrArg (fun σ : Gal(N/C) => (σ x : S)) hu))

set_option maxHeartbeats 1400000 in
theorem comes_from_stage (J C : Stage K) (z : finiteCocycles J)
    (hz : VanishesOn J z C.toIntermediateField) :
    ∃ c : finiteHTwo C, inflation C c = inflation J (project J z) := by
  let N := J ⊔ C
  have hJ : J ≤ N := le_sup_left
  have hC : C ≤ N := le_sup_right
  let : Algebra C N := (IntermediateField.inclusion hC).toAlgebra
  let : IsScalarTower K C N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C N S := IsScalarTower.of_algebraMap_eq' rfl
  let zN := (transition hJ).onCocycles z
  have value (a b : Gal(N/C)) : zN.val (a.restrictScalars K,b.restrictScalars K) = 0 := by
    obtain ⟨g,hg,eg⟩ := lifts_fixing C N a
    obtain ⟨h,hh,eh⟩ := lifts_fixing C N b
    apply embed_injective N
    rw [map_zero,← eg,← eh,← inflate_apply]
    exact (congrArg (fun u => u.val (g,h)) ((transition hJ).inflate_natural z)).trans (hz g hg h hh)
  let r : Gal(N/C) →* Gal(N/K) := AlgEquiv.restrictScalarsHom K
  let φ := finiteGaloisTowerUnitsRestrictionRepHom K C N
  have zero : groupCohomology.mapCocycles₂ r φ zN = 0 := by
    apply Subtype.ext
    funext p
    exact value p.1 p.2
  have hres : finiteGaloisTowerUnitsH2Restriction K C N (project N zN) = 0 := by
    exact (congrArg (fun f => f.hom zN) (groupCohomology.H2π_comp_map r φ)).trans
      ((congrArg (fun c => groupCohomology.H2π (Rep.ofAlgebraAutOnUnits C N) c) zero).trans
        (groupCohomology.H2π (Rep.ofAlgebraAutOnUnits C N)).hom.map_zero)
  obtain ⟨c,hc⟩ := finiteGaloisTowerUnitsH2Restriction_ker_le_inflation_range K C N hres
  refine ⟨c,?_⟩
  calc
    _ = inflation N ((transition hC).onClasses c) := (inflation_transition hC c).symm
    _ = inflation N (project N zN) := congrArg (inflation N) hc
    _ = _ := by rw [← (transition hJ).project_natural, inflation_transition]

end
end Fpt.BrauerReciprocity
