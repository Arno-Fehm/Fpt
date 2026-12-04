import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantExtension
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.NumberTheory.LocalField.Unramified.Existence

/-! A Kummer root fixed over the algebraic constants has divisible valuation. We locate
the root in an actual finite unramified extension of the completion. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open FunctionField IntermediateField TauCeti ValuativeRel Polynomial

variable {k K S : Type} [Field k] [CharP k 3] [Finite k]
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field S] [Algebra K S] [Algebra k S] [CharP 𝓀[K] 3]

/-- A separable constant over a finite field is fixed by a positive Frobenius power. -/
theorem finite_frobenius_period {x : S} (hx : x ∈ separableClosure k S) :
    ∃ n : ℕ+, x ^ (3 ^ (n:ℕ)) = x := by
  let C := IntermediateField.adjoin k ({x} : Set S)
  have : FiniteDimensional k C := adjoin.finiteDimensional (mem_separableClosure_iff.mp hx).isIntegral
  have : Finite C := Module.finite_of_finite k
  let : Fintype C := Fintype.ofFinite _
  have : CharP C 3 := charP_of_injective_algebraMap (algebraMap k C).injective 3
  let y : C := ⟨x, mem_adjoin_simple_self k x⟩
  obtain ⟨n, _, card⟩ := FiniteField.card C 3
  refine ⟨n, ?_⟩
  have fixed := congrArg (fun u : C => (u:S)) (FiniteField.pow_card y)
  change x ^ Fintype.card C = x at fixed
  rwa [card] at fixed

private theorem constant_mem_unramifiedLayer {x : S} (hx : x ∈ separableClosure k S) :
    ∃ n : ℕ+, x ∈ unramifiedExtension K S n := by
  let : Fintype 𝓀[K] := Fintype.ofFinite _
  obtain ⟨n, hn⟩ := finite_frobenius_period hx
  obtain ⟨d, _, hd⟩ := FiniteField.card 𝓀[K] 3
  have q : Nat.card 𝓀[K] = 3^(d:ℕ) := Nat.card_eq_fintype_card.trans hd
  refine ⟨n, rootSet_subset_unramifiedExtension K S _ ?_⟩
  rw [Polynomial.mem_rootSet_of_injective (algebraMap K S).injective
    (FiniteField.X_pow_card_pow_sub_X_ne_zero _ n.ne_zero Finite.one_lt_card),
    map_sub, map_pow, aeval_X, sub_eq_zero, q]
  have fixed : Function.IsFixedPt (· ^ (3^(n:ℕ))) x := hn
  have hi := fixed.iterate (d:ℕ)
  rwa [pow_iterate, Function.IsFixedPt, ← pow_mul, Nat.mul_comm (n:ℕ), pow_mul] at hi

/-- Every element of the geometric constant extension lies in a single finite
unramified extension of positive degree. There is no completeness assumption on `S`. -/
theorem geometric_mem_unramifiedLayer {x : S} (hx : x ∈ geometricConstantExtension k K S) :
    ∃ n : ℕ+, x ∈ unramifiedExtension K S n := by
  let U := fun n : ℕ+ => unramifiedExtension K S n
  have dir : Directed (· ≤ ·) U := fun i j =>
    ⟨i*j, unramifiedExtension_le_of_dvd (i*j).ne_zero (dvd_mul_right _ _),
      unramifiedExtension_le_of_dvd (i*j).ne_zero (dvd_mul_left _ _)⟩
  have H : geometricConstantExtension k K S ≤ ⨆ n, U n := by
    apply IntermediateField.adjoin_le_iff.2
    intro y hy
    obtain ⟨n, hn⟩ := constant_mem_unramifiedLayer (K:=K) hy
    exact le_iSup U n hn
  have mem := H hx
  rwa [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed dir, Set.mem_iUnion] at mem

variable [IsSepClosed S] [IsGalois K S]

/-- If the geometric local Galois group fixes an `m`-th root of `a`, then `m`
divides its normalized valuation. The proof uses ramification index one at the finite
unramified field of definition of the root. -/
theorem valuation_dvd_of_geometric_fixed_root (m : ℕ) (a : Kˣ) (x : Sˣ)
    (root : x^m = Units.map (algebraMap K S).toMonoidHom a)
    (fixed : ∀ σ : (geometricConstantExtension k K S).fixingSubgroup, σ.1 (x:S) = x) :
    (m : ℤ) ∣ (normalizedValuation K a).toAdd := by
  have mem : (x : S) ∈ geometricConstantExtension k K S := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (geometricConstantExtension k K S)]
    exact (IntermediateField.mem_fixedField_iff ..).2 (fun σ hσ => fixed ⟨σ,hσ⟩)
  obtain ⟨n, hn⟩ := geometric_mem_unramifiedLayer mem
  let L := unramifiedExtension K S n
  let _ := algebraicExtensionValuativeRel K L
  let _ := algebraicExtensionNormedFieldTopology K L
  have := algebraicExtension_valuativeExtension K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have hur : IsUnramified K L := isUnramified_unramifiedExtension n.ne_zero
  let y : Lˣ := Units.mk0 ⟨(x:S),hn⟩ (fun he => x.ne_zero (congrArg (fun t : L => (t:S)) he))
  have hy : Units.map (algebraMap K L : K →* L) a = y^m := by
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun u : Sˣ => (u:S)) root.symm
  refine ⟨(normalizedValuation L y).toAdd, ?_⟩
  rw [← hur.normalizedValuation_algebraMap a, hy, map_pow, toAdd_pow, nsmul_eq_mul]

end
end Fpt.MilneConstant.ShaTate
