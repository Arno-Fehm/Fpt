import Fpt.Section03.General.LocalExtensions
import Fpt.Section03.General.RamificationGroups
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.Profinite

/-! Finite residue representations for the absolute Galois group of an
actual completed place. Their intersection of kernels is the inertia group. -/
namespace Fpt.CompletedPlace
noncomputable section
open Fpt.LocalRamification IsLocalRing NNReal

variable {k : Type} [Field k] [Finite k] (ν : FinitePlace k)
local notation "K" => FieldAt (some ν : Place k)
local notation "S" => SeparableClosure K

def levelVal (M : FiniteGaloisIntermediateField K S) : Valuation M ℝ≥0 :=
  (finite_extension_spectral ν M).choose

instance levelDVR (M : FiniteGaloisIntermediateField K S) : IsDiscreteValuationRing (levelVal ν M).integer :=
  (finite_extension_spectral ν M).choose_spec.1

instance finite_levelResidue (M : FiniteGaloisIntermediateField K S) : Finite (ResidueField (levelVal ν M).integer) :=
  (finite_extension_spectral ν M).choose_spec.2.1

theorem level_invariant (M : FiniteGaloisIntermediateField K S) (g : M ≃ₐ[K] M) (x : M) :
    levelVal ν M (g x)=levelVal ν M x := (finite_extension_spectral ν M).choose_spec.2.2.1 g x

theorem level_extends (M : FiniteGaloisIntermediateField K S) (x : K) :
    (levelVal ν M (algebraMap K M x)≤1 ↔ Valued.v x≤1) ∧
    (levelVal ν M (algebraMap K M x)=1 ↔ Valued.v x=1) :=
  (finite_extension_spectral ν M).choose_spec.2.2.2.1 x

theorem levelVal_map {M N : FiniteGaloisIntermediateField K S} (f : M →ₐ[K] N) (x : M) :
    levelVal ν N (f x)=levelVal ν M x := by
  apply NNReal.eq
  exact ((finite_extension_spectral ν N).choose_spec.2.2.2.2 (f x)).trans
    ((placeSpectral_map _ f x).trans ((finite_extension_spectral ν M).choose_spec.2.2.2.2 x).symm)

/-- Restriction followed by the action on the finite extension's residue field. -/
def levelResidue (M : FiniteGaloisIntermediateField K S) :
    (S ≃ₐ[K] S) →* RingAut (ResidueField (levelVal ν M).integer) :=
  (residueAction (levelVal ν M) (level_invariant ν M)).comp (AlgEquiv.restrictNormalHom M)

def absoluteInertia : Subgroup (S ≃ₐ[K] S) := ⨅ M, (levelResidue ν M).ker

theorem inertia_at_level (M : FiniteGaloisIntermediateField K S) :
    absoluteInertia ν ≤ (levelResidue ν M).ker := iInf_le _ M

/-- The automorphism group of a finite field is cyclic even without a
chosen constant field, since every automorphism respects its prime field. -/
theorem ringAut_cyclic (F : Type*) [Field F] [Finite F] : IsCyclic (RingAut F) := by
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  let toAlg (e : RingAut F) : F ≃ₐ[ZMod p] F := { e with
    commutes' := fun x => DFunLike.congr_fun
      (Subsingleton.elim (e.toRingHom.comp (algebraMap (ZMod p) F)) (algebraMap _ _)) x }
  let f : RingAut F →* (F ≃ₐ[ZMod p] F) :=
    { toFun := toAlg, map_one' := rfl, map_mul' := fun _ _ => rfl }
  apply isCyclic_of_injective f
  intro x y h
  exact congrArg AlgEquiv.toRingEquiv h

private theorem residue_generator {G F : Type*} [Group G] [Field F] [Finite F] (ρ : G →* RingAut F) :
    ∃ g : G, ∀ x, ∃ n : ℕ, ρ x=(ρ g)^n := by
  let : IsCyclic (RingAut F) := ringAut_cyclic F
  let : Finite (RingAut F) := Finite.of_injective (fun e : RingAut F => (e : F → F)) DFunLike.coe_injective
  obtain ⟨d,hd⟩ := IsCyclic.exists_generator (α:=ρ.range)
  obtain ⟨g,hg⟩ := ρ.rangeRestrict_surjective d
  refine ⟨g,fun x => ?_⟩
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (hd (ρ.rangeRestrict x))
  refine ⟨n,?_⟩
  have he : ρ.rangeRestrict x=(ρ.rangeRestrict g)^n := by rw [hg]; exact hn.symm
  exact congrArg Subtype.val he

theorem levelResidue_generator (M : FiniteGaloisIntermediateField K S) :
    ∃ g : S ≃ₐ[K] S, ∀ x, ∃ n : ℕ, levelResidue ν M x=(levelResidue ν M g)^n :=
  residue_generator (levelResidue ν M)

end
end Fpt.CompletedPlace
