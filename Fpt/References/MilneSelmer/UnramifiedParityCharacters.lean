import Fpt.References.MilneGoodReduction.ResidueGenerator
import Fpt.References.MilneLocalEuler.ShapiroGalois
import Fpt.References.MilneLocalEuler.QuadraticCharacters

/-! Every closed subgroup of the local Galois group still has a
procyclic quotient by its intersection with inertia. Consequently at
most one nontrivial continuous quadratic character kills inertia. -/
namespace Fpt.MilneSelmer
open Fpt.CompletedPlace Fpt.MilneGoodReduction Fpt.MilneLocalEuler
noncomputable section

variable {k : Type} [Field k] [Finite k] (ν : FinitePlace k)

abbrev inertiaIn (H : Subgroup (LocalGroup ν)) := (absoluteInertia ν).comap H.subtype

private theorem cyclic_image_generator {H F : Type*} [Group H] [Field F] [Finite F] (ρ : H →* RingAut F) :
    ∃ g : H, ∀ h : H, ∃ n : ℕ, ρ h = (ρ g)^n := by
  have : IsCyclic (RingAut F) := ringAut_cyclic F
  have : Finite (RingAut F) := Finite.of_injective (fun e : RingAut F => (e : F → F)) DFunLike.coe_injective
  obtain ⟨d,hd⟩ := IsCyclic.exists_generator (α:=ρ.range)
  obtain ⟨g,hg⟩ := ρ.rangeRestrict_surjective d
  refine ⟨g,fun h => ?_⟩
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (hd (ρ.rangeRestrict h))
  exact ⟨n,congrArg Subtype.val (show ρ.rangeRestrict h = (ρ.rangeRestrict g)^n by rw [hg]; exact hn.symm)⟩

theorem exists_generator_mod_inertiaIn (H : Subgroup (LocalGroup ν))
    (hH : IsClosed (H : Set (LocalGroup ν))) :
    ∃ g : H, ∀ (T : Type*) [Group T] (π : H →* T), IsOpen (π.ker : Set H) →
      inertiaIn ν H ≤ π.ker → ∀ x : H, ∃ n : ℕ, π x = (π g)^n := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let ρ (M : ResidueLevel ν) := (levelResidue ν M).comp H.subtype
  have iKer : (⨅ M, (ρ M).ker) = inertiaIn ν H := by
    ext g
    exact Subgroup.mem_iInf.trans (Iff.symm Subgroup.mem_iInf)
  rw [← iKer]
  exact exists_common_generator ρ (fun h _ h' => levelResidue_kernel_anti ν h h')
    (fun M => (levelResidue_kernel_open ν M).preimage continuous_subtype_val)
    (fun M => cyclic_image_generator (ρ M))

theorem unramified_character_eq_one_or_eq (H : Subgroup (LocalGroup ν))
    (hH : IsClosed (H : Set (LocalGroup ν))) (χ χ₀ : H →ₜ* SignGroup)
    (hu : inertiaIn ν H ≤ χ.toMonoidHom.ker) (hu₀ : inertiaIn ν H ≤ χ₀.toMonoidHom.ker)
    (hn : χ₀ ≠ 1) : χ = 1 ∨ χ = χ₀ := by
  let π := χ.toMonoidHom.prod χ₀.toMonoidHom
  have ho : IsOpen (π.ker : Set H) := (isOpen_discrete {(1 : SignGroup × SignGroup)}).preimage
    (χ.continuous.prodMk χ₀.continuous)
  have hi : inertiaIn ν H ≤ π.ker := fun g hg => Prod.ext (hu hg) (hu₀ hg)
  obtain ⟨g,hg⟩ := exists_generator_mod_inertiaIn ν H hH
  have ht := hg _ π ho hi
  have h₀ : χ₀ g ≠ 1 := by
    intro he
    apply hn
    ext x
    obtain ⟨n,hn⟩ := ht x
    simpa [π,he] using congrArg Prod.snd hn
  by_cases he : χ g = 1
  · left
    ext x
    obtain ⟨n,hn⟩ := ht x
    simpa [π,he] using congrArg Prod.fst hn
  · right
    have same : χ g = χ₀ g :=
      (by decide : ∀ a b : SignGroup, a ≠ 1 → b ≠ 1 → a = b) _ _ he h₀
    ext x
    obtain ⟨n,hn⟩ := ht x
    exact (congrArg Prod.fst hn).trans ((congrArg (· ^ n) same).trans (congrArg Prod.snd hn).symm)

end
end Fpt.MilneSelmer
