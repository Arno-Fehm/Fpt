import Fpt.References.MilneConstant.ShaLocalMapMonodromy
import Fpt.References.MilneConstant.LocalPlaces
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-! Orders of elliptic Kummer functions at every place of a global function field. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField ValuativeRel TauCeti
open IsDedekindDomain
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

variable {k D : Type} [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]

omit [CharP k 3] in
private theorem place_finite_residue (w : AlgebraicCurve.Place k D) :
    Finite (w.toValuationSubring ⧸ w.heightOneSpectrum.asIdeal) :=
  FunctionField.finite_residueField k D w

omit [CharP k 3] [Finite k] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D] in
/-- The two normalizations agree whenever the residue field of the place is finite. -/
theorem completed_normalizedValuation_eq_ord_of_finite (w : AlgebraicCurve.Place k D)
    [Finite (w.toValuationSubring ⧸ w.heightOneSpectrum.asIdeal)] (a : Dˣ) :
    (normalizedValuation w.adicCompletion (Units.map (completionInclusion w).toMonoidHom a)).toAdd =
      w.ord (a:D) := by
  let b := Units.map (completionInclusion w).toMonoidHom a
  have hv := w.heightOneSpectrum.normalizedValuationWithZero_adicCompletion
    (K:=D) (algebraMap D w.adicCompletion (a:D))
  change normalizedValuationWithZero w.adicCompletion (b:w.adicCompletion) = _ at hv
  have had : Valued.v (algebraMap D w.adicCompletion (a:D)) = w.adicValuation (a:D) :=
    w.heightOneSpectrum.valuedAdicCompletion_eq_valuation' (K:=D) (a:D)
  rw [normalizedValuationWithZero_coe, had] at hv
  exact (congrArg WithZero.log hv).trans (WithZero.log_inv _)

omit [CharP k 3] in
/-- Identify an analytic normalized valuation in the completed field with the
order of the same element at its original algebraic-curve place. -/
theorem completed_normalizedValuation_eq_ord (w : AlgebraicCurve.Place k D) (a : Dˣ) :
    letI := place_finite_residue w
    (normalizedValuation w.adicCompletion (Units.map (completionInclusion w).toMonoidHom a)).toAdd =
      w.ord (a:D) := by
  let := place_finite_residue w
  exact completed_normalizedValuation_eq_ord_of_finite w a

variable [Algebra k (SeparableClosure D)]

/-- A locally soluble torsion cocycle forces every arithmetic closed-point order of
each scalar Kummer function of its geometric restriction to be divisible by `m`. -/
theorem global_elliptic_Kummer_ord (n m : ℕ)
    (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (a : Dˣ) (x : (SeparableClosure D)ˣ) (ζ : SeparableClosure D)
    (root : x^m = Units.map (algebraMap D (SeparableClosure D)).toMonoidHom a)
    (character : ∀ h : (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup,
      h.1 (x:SeparableClosure D) = ζ ^ (φ (torsionValue n z tz h.1)).val * (x:SeparableClosure D))
    (w : AlgebraicCurve.Place k D) : (m:ℤ) ∣ w.ord (a:D) := by
  let := place_finite_residue w
  let v := completionInclusion w
  let : Algebra k (SeparableClosure w.adicCompletion) :=
    ((algebraMap w.adicCompletion (SeparableClosure w.adicCompletion)).comp (v.comp (algebraMap k D))).toAlgebra
  have : CharP D 3 := charP_of_injective_algebraMap (algebraMap k D).injective 3
  have : CharP w.adicCompletion 3 := charP_of_injective_algebraMap (algebraMap D w.adicCompletion).injective 3
  exact (completed_normalizedValuation_eq_ord w a) ▸
    global_elliptic_Kummer_valuation (k:=k) v n m z tz (localSol w) φ a x ζ root character

end
end Fpt.MilneConstant.ShaTate
