import Fpt.References.MilneGoodReduction.Procyclic
import Fpt.References.MilneGoodReduction.ResidueAction
import Fpt.Section03.General.AbsoluteInertia

/-! A generator modulo the absolute inertia group of a finite place. The
inertia used in Fpt is the intersection of kernels of the actions on the
finite residue fields. These kernels decrease as the splitting field grows. -/

namespace Fpt.MilneGoodReduction
noncomputable section
open Fpt.CompletedPlace Fpt.LocalRamification IsLocalRing
open scoped NNReal

variable {k : Type} [Field k]
abbrev Completion (ν : FinitePlace k) := FieldAt (some ν : Place k)
abbrev LocalGroup (ν : FinitePlace k) := Gal(SeparableClosure (Completion ν)/Completion ν)
abbrev ResidueLevel (ν : FinitePlace k) :=
  FiniteGaloisIntermediateField (Completion ν) (SeparableClosure (Completion ν))

variable [Finite k] (ν : FinitePlace k)

/-- Being trivial on the residue of a larger finite Galois extension forces
triviality on every smaller residue field. -/
theorem levelResidue_kernel_anti {M N : ResidueLevel ν} (hle : M ≤ N) :
    (levelResidue ν N).ker ≤ (levelResidue ν M).ker := by
  intro g hg
  let j : M →ₐ[Completion ν] N := IntermediateField.inclusion hle
  have hcomm (x : M) : j (g.restrictNormal M x) = g.restrictNormal N (j x) := by
    apply Subtype.ext
    exact (g.restrictNormal_commutes M x).trans (g.restrictNormal_commutes N (j x)).symm
  exact restrict_trivial_residue_action (levelVal ν M) (levelVal ν N) (level_invariant ν M)
    (level_invariant ν N) j (levelVal_map ν j) (g.restrictNormal M) (g.restrictNormal N) hcomm hg

private theorem open_kernel_comp {G H J : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [Group J] (f : G →* H) (p : H →* J)
    (ho : IsOpen (f.ker : Set G)) : IsOpen ((p.comp f).ker : Set G) := by
  have h : f.ker ≤ (p.comp f).ker := fun g hg => (congrArg p (show f g = 1 from hg)).trans p.map_one
  exact Subgroup.isOpen_mono h ho

theorem levelResidue_kernel_open (M : ResidueLevel ν) : IsOpen ((levelResidue ν M).ker : Set (LocalGroup ν)) := by
  let r : LocalGroup ν →* Gal(M/Completion ν) := AlgEquiv.restrictNormalHom M
  have ho : IsOpen (r.ker : Set (LocalGroup ν)) := by
    rw [show r.ker = M.toIntermediateField.fixingSubgroup from M.toIntermediateField.restrictNormalHom_ker]
    exact M.toIntermediateField.fixingSubgroup_isOpen
  exact open_kernel_comp r (residueAction (levelVal ν M) (level_invariant ν M)) ho

/-- A lift of a topological generator of the absolute unramified quotient.
It generates every open-kernel quotient that annihilates absolute inertia. -/
theorem exists_generator_mod_inertia :
    ∃ g : LocalGroup ν, ∀ (H : Type*) [Group H] (π : LocalGroup ν →* H),
      IsOpen (π.ker : Set (LocalGroup ν)) → absoluteInertia ν ≤ π.ker →
      ∀ x : LocalGroup ν, ∃ n : ℕ, π x = (π g)^n :=
  exists_common_generator (levelResidue ν) (levelResidue_kernel_anti ν)
    (levelResidue_kernel_open ν) (levelResidue_generator ν)

end
end Fpt.MilneGoodReduction
