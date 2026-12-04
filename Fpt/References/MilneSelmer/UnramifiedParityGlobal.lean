import Fpt.References.MilneSelmer.UnramifiedParity
import Fpt.References.MilneSelmer.UnramifiedParityDensity

/-! At a finite place, a global Kummer square root fixed by inertia over
the local compositum gives a square in the value group of the original
global field. -/
namespace Fpt.MilneSelmer
open Fpt.CompletedPlace Fpt.MilneGoodReduction
open scoped NNReal
noncomputable section

variable {k L : Type} [Field k] [CharP k 3] [Finite k] (ν : FinitePlace k) [Field L]
  [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
local notation "Kv" => Completion ν
local notation "Ks" => SeparableClosure Kv

theorem finite_localSpan (j : L →+* Ks)
    (comm : ∀ x : RatFunc k, j (algebraMap (RatFunc k) L x) = algebraMap Kv Ks (inclusion (some ν : Place k) x)) :
    FiniteDimensional Kv (localSpan (K:=Kv) j) := by
  let b := Module.finBasis (RatFunc k) L
  let X := Set.range (fun i => j (b i))
  let N := FiniteGaloisIntermediateField.adjoin Kv X
  have hN (x : L) : j x ∈ N.toIntermediateField := by
    rw [← b.sum_repr x, map_sum]
    apply N.toIntermediateField.sum_mem
    intro i _
    rw [Algebra.smul_def, map_mul, comm]
    exact N.toIntermediateField.mul_mem (N.toIntermediateField.algebraMap_mem _)
      (FiniteGaloisIntermediateField.subset_adjoin Kv X (Set.mem_range_self i))
  have h : localSpan (K:=Kv) j ≤ N.toIntermediateField :=
    IntermediateField.adjoin_le_iff.mpr (fun _ ⟨x,e⟩ => e ▸ hN x)
  let m := IntermediateField.inclusion h
  exact Module.Finite.of_injective m.toLinearMap m.injective

theorem global_value_square_of_inertia_fixes_root (j : L →+* Ks)
    (comm : ∀ x : RatFunc k, j (algebraMap (RatFunc k) L x) = algebraMap Kv Ks (inclusion (some ν : Place k) x))
    (a : Lˣ) (t : Ks) (ht : t^2 = j (a:L))
    (hi : ∀ g : (localSpan (K:=Kv) j).fixingSubgroup, g.val ∈ absoluteInertia ν → g.val t = t) :
    ∃ b : Lˣ, placeSpectral (some ν : Place k) Ks (j (a:L)) = (placeSpectral (some ν : Place k) Ks (j (b:L)))^2 := by
  let E := localSpan (K:=Kv) j
  have : FiniteDimensional Kv E := finite_localSpan ν j comm
  let f := intoLocalSpan (K:=Kv) j
  let u := Units.map f.toMonoidHom a
  obtain ⟨c,hc⟩ := value_square_of_inertia_fixes_root ν E u t ht hi
  obtain ⟨b,hb⟩ := subfieldVal_lift ν j comm c.val
  have hn : b ≠ 0 := by
    intro e
    have hv : subfieldVal ν E c.val = 0 := by simpa [e] using hb.symm
    exact c.ne_zero ((map_eq_zero _).mp hv)
  refine ⟨Units.mk0 b hn,?_⟩
  calc
    placeSpectral (some ν : Place k) Ks (j (a:L)) = (subfieldVal ν E u.val : ℝ) :=
      (subfieldVal_spectral ν E u.val).symm
    _ = ((subfieldVal ν E (f b) : ℝ))^2 := by rw [hc, hb, NNReal.coe_pow]
    _ = _ := congrArg (· ^ 2) (subfieldVal_spectral ν E (f b))

end
end Fpt.MilneSelmer
