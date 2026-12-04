import Fpt.Section03.General.FrobeniusCohomology
import Mathlib.Topology.Algebra.OpenSubgroup

/-! A compact group with a directed family of cyclic discrete quotients has
a simultaneous lift of a generator. Every discrete quotient with open
kernel containing the intersection is detected at a single finite level. -/

namespace Fpt.MilneGoodReduction
noncomputable section
open Set Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
  {D : ι → Type*} [∀ i, Group (D i)] (ρ : ∀ i, G →* D i)

private def Generates {H : Type*} [Group H] (π : G →* H) (g : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, π x = (π g)^n

private theorem transfer_powers {H J : Type*} [Group H] [Group J]
    (π : G →* H) (τ : G →* J) (hle : π.ker ≤ τ.ker)
    {g : G} (hg : Generates π g) : Generates τ g := by
  intro x
  obtain ⟨n,hn⟩ := hg x
  refine ⟨n, ?_⟩
  have h : x * (g^n)⁻¹ ∈ π.ker := by
    change π (x * (g^n)⁻¹) = 1
    simp [hn]
  have h' : τ (x * (g^n)⁻¹) = 1 := hle h
  exact mul_inv_eq_one.mp (by simpa only [map_mul, map_inv, map_pow] using h')

variable (dec : ∀ {i j : ι}, i ≤ j → (ρ j).ker ≤ (ρ i).ker)
  (op : ∀ i, IsOpen ((ρ i).ker : Set G))

include op in
private theorem generators_closed (i : ι) : IsClosed {g : G | Generates (ρ i) g} := by
  letI : TopologicalSpace (D i) := ⊥
  letI : DiscreteTopology (D i) := ⟨rfl⟩
  have hc : Continuous (ρ i) :=
    Fpt.ResidueGalois.continuous_on_cosets (ρ i) (op i) id
  exact (isClosed_discrete {d : D i | ∀ x : G, ∃ n : ℕ, ρ i x = d^n}).preimage hc

include dec op in
/-- The kernel of any discrete quotient containing inertia contains a whole
finite residue-action kernel. -/
theorem exists_level_kernel_le {H : Type*} [Group H] (π : G →* H)
    (hπ : IsOpen (π.ker : Set G)) (hI : (⨅ i, (ρ i).ker) ≤ π.ker) :
    ∃ i, (ρ i).ker ≤ π.ker := by
  let C (i : ι) : Set G := (ρ i).ker
  have hd : Directed (· ⊇ ·) C := fun i j =>
    ⟨i ⊔ j, dec le_sup_left, dec le_sup_right⟩
  have hc (i : ι) : IsClosed (C i) := (ρ i).ker.isClosed_of_isOpen (op i)
  apply exists_subset_nhds_of_isCompact' hd (fun i => (hc i).isCompact) hc
  apply hπ.mem_nhdsSet.mpr
  intro g hg
  exact hI (Subgroup.mem_iInf.mpr (Set.mem_iInter.mp hg))

include dec op in
/-- A single element generates the image of every finite residue
representation, and therefore every open-kernel quotient killing inertia. -/
theorem exists_common_generator (cyc : ∀ i, ∃ g : G, ∀ x : G, ∃ n : ℕ, ρ i x = (ρ i g)^n) :
    ∃ g : G, ∀ (H : Type*) [Group H] (π : G →* H),
      IsOpen (π.ker : Set G) → (⨅ i, (ρ i).ker) ≤ π.ker →
      ∀ x : G, ∃ n : ℕ, π x = (π g)^n := by
  let C (i : ι) : Set G := {g | Generates (ρ i) g}
  have hd : Directed (· ⊇ ·) C := fun i j =>
    ⟨i ⊔ j, fun _ => transfer_powers _ _ (dec le_sup_left),
      fun _ => transfer_powers _ _ (dec le_sup_right)⟩
  have hnon := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hd cyc
    (fun i => (generators_closed ρ op i).isCompact) (generators_closed ρ op)
  obtain ⟨g,hg⟩ := hnon
  refine ⟨g, ?_⟩
  intro H _ π hπ hI
  obtain ⟨i,hi⟩ := exists_level_kernel_le ρ dec op π hπ hI
  exact transfer_powers _ _ hi (Set.mem_iInter.mp hg i)

end
end Fpt.MilneGoodReduction
