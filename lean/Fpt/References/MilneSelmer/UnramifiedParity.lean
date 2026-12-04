import Fpt.References.MilneSelmer.UnramifiedParityUnits

/-! Over a finite extension of a completed finite place, a quadratic
character trivial on inertia represents a square up to a valuation unit.
The value of its defining element is therefore a square in the value
group of that extension itself. -/
namespace Fpt.MilneSelmer
open Fpt.CompletedPlace Fpt.MilneGoodReduction Fpt.MilneLocalEuler
noncomputable section
set_option maxHeartbeats 800000

private def pullbackCharacter {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (e : G ≃ₜ* H) : (H →ₜ* SignGroup) →* (G →ₜ* SignGroup) where
  toFun χ := χ.comp (e : G →ₜ* H)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem pullbackCharacter_injective {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (e : G ≃ₜ* H) : Function.Injective (pullbackCharacter e) :=
  fun _ _ h => ContinuousMonoidHom.ext (fun y => by
    obtain ⟨x,rfl⟩ := e.surjective y
    exact DFunLike.congr_fun h x)

theorem character_one_iff_fixes_root {F T : Type*} [Field F] [Field T] [Algebra F T] [IsGalois F T]
    [IsSepClosed T] [NeZero (2:T)] (a : Fˣ) (t : T) (ht : t^2 = algebraMap F T (a:F))
    (g : Gal(T/F)) : quadraticCharacterMap (S:=T) a g = 1 ↔ g t = t := by
  have he := quadraticCharacterMap_on_root a t ht g
  have ht₀ : t ≠ 0 := fun h => a.ne_zero ((algebraMap F T).injective (by simpa [h] using ht.symm))
  constructor
  · intro h
    simpa [h] using he
  · intro h
    by_contra hn
    have hn' : (signUnit T (quadraticCharacterMap (S:=T) a g) : T) = -1 := by simp [signUnit,hn]
    rw [h,hn'] at he
    exact (mul_ne_zero (NeZero.ne (2:T)) ht₀) (by linear_combination he)

variable {k : Type} [Field k] [CharP k 3] [Finite k] (ν : FinitePlace k)
local notation "Kv" => Completion ν
local notation "Ks" => SeparableClosure Kv

local instance : CharP Kv 3 := ((inclusion (some ν : Place k)).charP_iff_charP 3).mp inferInstance
local instance : CharP Ks 3 := ((algebraMap Kv Ks).charP_iff_charP 3).mp inferInstance
local instance : NeZero (2:Ks) := ⟨fun h => one_ne_zero (by linear_combination (CharP.cast_eq_zero Ks 3) - h)⟩

/-- The Kummer character of an orbit-field element, viewed on the
subgroup of the original absolute Galois group fixing that field. -/
def subfieldCharacter (E : IntermediateField Kv Ks) : Eˣ →* (E.fixingSubgroup →ₜ* SignGroup) :=
  (pullbackCharacter (Shapiro.fixingGaloisEquiv E)).comp (quadraticCharacterMap (S:=Ks))

theorem subfieldCharacter_ker (E : IntermediateField Kv Ks) (a : Eˣ) :
    subfieldCharacter ν E a = 1 ↔ a ∈ (powMonoidHom 2 : Eˣ →* Eˣ).range := by
  rw [← quadraticCharacterMap_ker (S:=Ks), MonoidHom.mem_ker]
  exact (pullbackCharacter_injective (Shapiro.fixingGaloisEquiv E)).eq_iff' (map_one _)

theorem subfieldCharacter_unit_unramified (E : IntermediateField Kv Ks) [FiniteDimensional Kv E]
    (u : Eˣ) (hu : subfieldVal ν E (u:E) = 1) :
    inertiaIn ν E.fixingSubgroup ≤ (subfieldCharacter ν E u).toMonoidHom.ker := by
  intro g hg
  have : NeZero ((2 : ℕ) : Ks) := inferInstanceAs (NeZero (2:Ks))
  obtain ⟨t,ht⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap E Ks (u:E)) 2
  exact (character_one_iff_fixes_root u t ht (E.fixingSubgroupEquiv g)).mpr
    (inertia_fixes_unit_root ν E u hu t ht g hg)

theorem unit_times_square_of_unramified (E : IntermediateField Kv Ks) [FiniteDimensional Kv E]
    (a : Eˣ) (h : inertiaIn ν E.fixingSubgroup ≤ (subfieldCharacter ν E a).toMonoidHom.ker) :
    ∃ (u t : Eˣ), subfieldVal ν E (u:E) = 1 ∧ a = u * t^2 := by
  have : CharP E 3 := ((algebraMap Kv E).charP_iff_charP 3).mp inferInstance
  obtain ⟨u,hu,hn⟩ := exists_nonsquare_unit (subfieldVal ν E)
  have hnχ : subfieldCharacter ν E u ≠ 1 := fun e => hn ((subfieldCharacter_ker ν E u).mp e)
  have hclosed := InfiniteGalois.fixingSubgroup_isClosed E
  rcases unramified_character_eq_one_or_eq ν E.fixingSubgroup hclosed
      (subfieldCharacter ν E a) (subfieldCharacter ν E u) h
      (subfieldCharacter_unit_unramified ν E u hu) hnχ with ha | ha
  · obtain ⟨t,ht⟩ := (subfieldCharacter_ker ν E a).mp ha
    change t^2 = a at ht
    exact ⟨1,t,map_one _,by simpa only [one_mul] using ht.symm⟩
  · have had : subfieldCharacter ν E (a/u) = 1 := by
      rw [map_div, ha, div_self']
    obtain ⟨t,ht⟩ := (subfieldCharacter_ker ν E (a/u)).mp had
    change t^2 = a/u at ht
    exact ⟨u,t,hu,div_eq_iff_eq_mul'.mp ht.symm⟩

theorem value_square_of_unramified (E : IntermediateField Kv Ks) [FiniteDimensional Kv E]
    (a : Eˣ) (h : inertiaIn ν E.fixingSubgroup ≤ (subfieldCharacter ν E a).toMonoidHom.ker) :
    ∃ t : Eˣ, subfieldVal ν E (a:E) = (subfieldVal ν E (t:E))^2 := by
  obtain ⟨u,t,hu,rfl⟩ := unit_times_square_of_unramified ν E a h
  exact ⟨t,by simp [hu]⟩

/-- The same criterion expressed directly on a square root in the
separable closure, for use after a global-to-local embedding. -/
theorem value_square_of_inertia_fixes_root (E : IntermediateField Kv Ks) [FiniteDimensional Kv E]
    (a : Eˣ) (t : Ks) (ht : t^2 = (a.val:Ks))
    (hi : ∀ g : E.fixingSubgroup, g.val ∈ absoluteInertia ν → g.val t = t) :
    ∃ b : Eˣ, subfieldVal ν E (a:E) = (subfieldVal ν E (b:E))^2 := by
  apply value_square_of_unramified
  intro g hg
  exact (character_one_iff_fixes_root a t ht (E.fixingSubgroupEquiv g)).mpr (hi g hg)

end
end Fpt.MilneSelmer
