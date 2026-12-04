import Fpt.References.MilneConstant.ShaLocalDivision
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.LocalField.Teichmuller

/-! Over an equal-characteristic local field the residue fields of all finite extensions
are represented by separable constants. This kills the geometric monodromy of local
elliptic Kummer classes on the original separable closure. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.LocalRamification Fpt.EllipticGalois Fpt.Kummer
open ValuativeRel IsLocalRing TauCeti Polynomial
attribute [local instance] Classical.decEq

variable {k K S : Type} [Field k] [CharP k 3] [Field K] [CharP K 3] [Field S]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra K S] [Algebra k S] [IsGalois K S]

private theorem residue_char_three (L : Type) [Field L] [ValuativeRel L] [CharP L 3] :
    CharP 𝓀[L] 3 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
  have h : (3 : 𝒪[L]) = 0 := Subtype.ext (CharP.cast_eq_zero L 3)
  exact (map_ofNat (residue 𝒪[L]) 3).symm.trans ((congrArg (residue 𝒪[L]) h).trans (map_zero _))

private theorem teichmuller_is_constant (M : FiniteGaloisIntermediateField K S)
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] (a : 𝓀[M]) :
    ((teichmullerLift M a : M) : S) ∈ separableClosure k S := by
  have : CharP M 3 := charP_of_injective_algebraMap (algebraMap K M).injective 3
  have : CharP 𝓀[M] 3 := residue_char_three M
  let : Fintype 𝓀[M] := Fintype.ofFinite _
  obtain ⟨d, _, hcard⟩ := FiniteField.card 𝓀[M] 3
  have qdvd : 3 ∣ Nat.card 𝓀[M] := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self _ d.ne_zero
  have root := congrArg (fun x : 𝒪[M] => ((x : M) : S)) (teichmullerLift_pow_natCard M a)
  change (((teichmullerLift M a : M) : S)) ^ Nat.card 𝓀[M] = _ at root
  apply mem_separableClosure_iff.mpr
  apply (galois_poly_separable (K:=k) 3 (Nat.card 𝓀[M]) qdvd).of_dvd
  exact minpoly.dvd k _ (by rw [map_sub, map_pow, aeval_X, root, sub_self])

/-- Every residue class in a finite Galois extension has a constant representative.
Consequently geometric automorphisms lie in the inertia group used in Fpt's reduction theorem. -/
theorem finite_geometric_mem_inertia (σ : Gal(S/K))
    (geo : ∀ x ∈ separableClosure k S, σ x = x) (M : FiniteGaloisIntermediateField K S)
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension K M] :
    σ.restrictNormal M ∈ inertia (valuation M) (fun τ x => τ.valuation_eq x) := by
  let v := valuation M
  let hv := fun (τ : Gal(M/K)) (x : M) => τ.valuation_eq x
  change residueAction v hv (σ.restrictNormal M) = 1
  apply RingEquiv.ext
  intro a
  let ω := teichmullerLift M a
  have fixed : integersAction v hv (σ.restrictNormal M) ω = ω := by
    apply Subtype.ext
    apply Subtype.ext
    exact (σ.restrictNormal_commutes M (ω : M)).trans (geo _ (teichmuller_is_constant M a))
  calc
    residueAction v hv (σ.restrictNormal M) a =
        residueAction v hv (σ.restrictNormal M) (residue 𝒪[M] ω) :=
      congrArg _ (residue_teichmullerLift M a).symm
    _ = residue 𝒪[M] (integersAction v hv (σ.restrictNormal M) ω) := rfl
    _ = residue 𝒪[M] ω := congrArg (residue 𝒪[M]) fixed
    _ = a := residue_teichmullerLift M a

/-- On the separable closure of a characteristic-three local field, any geometric
automorphism fixing a `2^n`-multiple on the constant elliptic curve fixes the point itself. -/
theorem local_geometric_fixes_division [dS : DecidableEq S] (σ : Gal(S/K))
    (geo : ∀ x ∈ separableClosure k S, σ x = x) (n : ℕ) (Q : Points (constantModel K) S)
    (hQ : σ • ((2:ℕ)^n • Q) = (2:ℕ)^n • Q) : σ • Q = Q := by
  apply fixes_division_of_finite_fields (constantModel K) σ n _ Q hQ
  intro M q hq
  let _ := algebraicExtensionValuativeRel K M
  let _ := algebraicExtensionNormedFieldTopology K M
  have := algebraicExtension_valuativeExtension K M
  have := finiteExtension_isNonarchimedeanLocalField K M
  have : CharP M 3 := charP_of_injective_algebraMap (algebraMap K M).injective 3
  exact finiteInertia_fixes_division (valuation M) (fun τ x => τ.valuation_eq x)
    ⟨_, finite_geometric_mem_inertia σ geo M⟩ n q hq

/-- A locally soluble torsion cocycle has zero restriction to the geometric local
Galois subgroup, at every prime-power level in the original coordinate representation. -/
theorem local_trivial_geometric_vanishing [DecidableEq S] (σ : Gal(S/K))
    (geo : ∀ x ∈ separableClosure k S, σ x = x) (n : ℕ)
    (z : cocycles (Gal(S/K)) (Points (constantModel K) S))
    (tors : (2:ℕ)^n • z = 0) (boundary : z ∈ (coboundary _ _).range) : z.1 σ = 0 :=
  local_coboundary_vanishes_on_division_inertia σ n z tors boundary (local_geometric_fixes_division σ geo n)

end
end Fpt.MilneConstant.ShaTate
