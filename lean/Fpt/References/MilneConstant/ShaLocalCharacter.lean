import Fpt.References.MilneConstant.ShaLocalConstants
import Fpt.References.MilneConstant.ShaLocalDivisibility
import Fpt.References.MilneConstant.JacobianTate

/-! Scalar Kummer characters of locally soluble elliptic torsion cocycles
have valuation divisible by their order. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField ValuativeRel TauCeti
attribute [local instance] Classical.decEq

section Values
variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction G A]

/-- A cocycle killed by `2^n`, evaluated in the actual `2^n`-torsion of its coefficients. -/
def torsionValue (n : ℕ) (z : cocycles G A) (hz : (2:ℤ)^n • z = 0) (g : G) : JacobianTate.torsion A n :=
  ⟨z.1 g, congrArg (fun c : cocycles G A => c.1 g) hz⟩

end Values

variable {k K S : Type} [Field k] [CharP k 3] [Finite k] [Field K] [CharP K 3] [Field S]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra K S] [Algebra k S] [IsSepClosed S] [IsGalois K S] [dS : DecidableEq S]

/-- For a locally soluble elliptic cocycle, a scalar projection of its geometric
monodromy can only represent Kummer functions with divisible normalized valuation.
The arbitrary projection is defined just on elliptic torsion. -/
theorem local_elliptic_Kummer_valuation (n m : ℕ) (W : WeierstrassCurve K)
    (model : W = constantModel K) (z : cocycles Gal(S/K) (Points W S)) (tors : (2:ℤ)^n • z = 0)
    (boundary : z ∈ (coboundary _ _).range) (φ : JacobianTate.torsion (Points W S) n →+ ZMod m)
    (a : Kˣ) (x : Sˣ) (ζ : S) (root : x^m = Units.map (algebraMap K S).toMonoidHom a)
    (character : ∀ h : (geometricConstantExtension k K S).fixingSubgroup,
      h.1 (x:S) = ζ ^ (φ (torsionValue n z tors h.1)).val * (x:S)) :
    (m : ℤ) ∣ (normalizedValuation K a).toAdd := by
  have : CharP 𝓀[K] 3 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
    have h : (3 : 𝒪[K]) = 0 := Subtype.ext (CharP.cast_eq_zero K 3)
    exact (map_ofNat (IsLocalRing.residue 𝒪[K]) 3).symm.trans
      ((congrArg (IsLocalRing.residue 𝒪[K]) h).trans (map_zero _))
  subst W
  apply valuation_dvd_of_geometric_fixed_root (k:=k) m a x root
  intro h
  have ht : (2:ℕ)^n • z = 0 := by exact_mod_cast tors
  have fix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp h.2
  have van := local_trivial_geometric_vanishing (k:=k) h.1
    (fun c hc => fix c (IntermediateField.subset_adjoin _ _ hc)) n z ht boundary
  have value : torsionValue n z tors h.1 = 0 := Subtype.ext van
  rw [character h, value, map_zero, ZMod.val_zero, pow_zero, one_mul]

end
end Fpt.MilneConstant.ShaTate
