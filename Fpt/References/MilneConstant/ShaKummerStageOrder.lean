import Fpt.References.MilneConstant.ShaKummerPlace
import Fpt.References.MilneConstant.ShaKummerStageLocal
import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional

/-! Orders of functions over finite constant stages, using local solubility over the
original field. Scalar Kummer functions and cocycles need not have the same field of definition. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField ValuativeRel TauCeti
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {k D : Type} [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k (SeparableClosure D)]

variable [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
local notation "S" => SeparableClosure D

/-- Local solubility over `D` implies divisible orders for Kummer functions descending
to any finite Galois stage `B`. No new local-solubility hypothesis over `B` is used. -/
theorem finite_stage_Kummer_ord (B : FiniteGaloisIntermediateField D S)
    [Algebra k B] [IsScalarTower k D B]
    (n m : ℕ) (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (a : Bˣ) (x : Sˣ) (ζ : S) (root : x^m = Units.map (algebraMap B S).toMonoidHom a)
    (character : ∀ h : (geometricConstantExtension k D S).fixingSubgroup,
      h.1 (x:S) = ζ ^ (φ (torsionValue n z tz h.1)).val * (x:S))
    (w : AlgebraicCurve.Place k B) : (m:ℤ) ∣ w.ord (a:B) := by
  let v := completionInclusion w
  let i := completionInclusion (w.restrict D)
  let r := w.kw_ffgc_adicCompletionComap D
  let C := w.adicCompletion
  have : Finite (w.restrict D).ResidueField := finite_residueField k D _
  have := w.finite_residueField_of_finiteDimensional (F:=D)
  have hr : Finite w.ResidueField :=
    Module.finite_of_finite (w.restrict D).ResidueField
  let : Finite (w.toValuationSubring ⧸ w.heightOneSpectrum.asIdeal) := hr
  let : Algebra k (SeparableClosure C) :=
    ((algebraMap C (SeparableClosure C)).comp (v.comp (algebraMap k B))).toAlgebra
  have : CharP B 3 := charP_of_injective_algebraMap (algebraMap k B).injective 3
  have : CharP C 3 := charP_of_injective_algebraMap (algebraMap B C).injective 3
  have : CharP 𝓀[C] 3 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
    have h : (3 : 𝒪[C]) = 0 := Subtype.ext (CharP.cast_eq_zero C 3)
    exact (map_ofNat (IsLocalRing.residue 𝒪[C]) 3).symm.trans
      ((congrArg (IsLocalRing.residue 𝒪[C]) h).trans (map_zero _))
  rw [← completed_normalizedValuation_eq_ord_of_finite w a]
  exact square_Kummer_valuation B v i r
    (fun u => (w.adicCompletionComap_algebraMap_algebraMap D u).symm)
    n m z tz (localSol (w.restrict D)) φ a x ζ root character

end
end Fpt.MilneConstant.ShaTate
