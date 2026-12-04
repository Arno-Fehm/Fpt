import Fpt.References.MilneConstant.ShaGeometricRealization
import Fpt.References.MilneConstant.ShaKummerPowerClass
import Fpt.References.MilneConstant.ShaScalarConjugation

/-! Retaining a chosen arithmetic Kummer function and its Galois conjugate
before taking the quotient modulo powers. Both functions come from the same
finite Galois constant stage. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField IntermediateField
attribute [local instance] Classical.decEq
set_option quotPrecheck false
variable {k κ D : Type} [Field k] [CharP k 3] [Finite k] [Field κ] [IsAlgClosed κ]
  [Field D] [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D]
  [FunctionField k D] [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
  (C : Scheme.{0}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
  [curve : IsCurve (C ↘ Spec (.of κ))] [smooth : SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "A" => GeometricPoints (constantModel D)

/-- Scalar coordinate of the conjugate Kummer root. Conjugation of the
elliptic character precomposes with the inverse action on E[2ⁿ]. -/
def conjugateCoordinate (n m : ℕ) (s : Galois D) (φ : JacobianTate.torsion A n →+ ZMod m) :
    JacobianTate.torsion A n →+ ZMod m :=
  φ.comp (JacobianTate.action (DistribMulAction.toAddMonoidEnd (Galois D) A s⁻¹) n)

/-- If the arithmetic action on this torsion level is multiplication by
`r`, multiplying the conjugated coordinate by `r` restores the coordinate. -/
theorem zsmul_conjugateCoordinate (n m : ℕ) (s : Galois D) (r : ℤ)
    (scalar : ∀ P : A, (2:ℤ)^n • P = 0 → s • P = r • P)
    (φ : JacobianTate.torsion A n →+ ZMod m) : r • conjugateCoordinate n m s φ = φ := by
  ext x
  let t := JacobianTate.action (DistribMulAction.toAddMonoidEnd (Galois D) A s⁻¹) n x
  change r • φ t = φ x
  rw [← map_zsmul]
  apply congrArg φ
  apply Subtype.ext
  change r • t.val = x.val
  rw [← scalar t.val t.property]
  exact smul_inv_smul s x.val

/-- The cyclotomic factor `r²` on a conjugated coordinate leaves the single
scalar `r` expected on the geometric Picard group. -/
theorem cyclotomic_zsmul_conjugateCoordinate (n m : ℕ) (s : Galois D) (r : ℤ)
    (scalar : ∀ P : A, (2:ℤ)^n • P = 0 → s • P = r • P)
    (φ : JacobianTate.torsion A n →+ ZMod m) : (r*r) • conjugateCoordinate n m s φ = r • φ := by
  rw [mul_smul,zsmul_conjugateCoordinate n m s r scalar φ]

include curve smooth in
theorem stageKummerFunction (e : (Δ) ≃+* F) (B : FiniteGaloisIntermediateField D S)
    (inc : B.toIntermediateField ≤ Δ) (n m : ℕ) [NeZero m]
    (z : cocycles (Galois D) A) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion A n →+ ZMod m) (a : Bˣ) (x : Sˣ) (ξ : Δ)
    (root : x^m = Units.map (algebraMap B S).toMonoidHom a)
    (char : ∀ h : (Δ).fixingSubgroup, h.1 (x:S) = (ξ:S)^(φ (torsionValue n z tz h.1)).val * (x:S)) :
    ∃ f : KummerFunction C.div (algebraMap F Ω (e ξ))
        (fun g => φ (torsionValue n z tz ((geometricCurveMap (k:=k) (D:=D) e.toRingHom).res g))),
      f.function.val = Additive.ofMul
        (Units.map (e.toRingHom.comp (IntermediateField.inclusion inc).toRingHom).toMonoidHom a) := by
  let j := IntermediateField.inclusion inc
  have div := stage_function_divisor (k:=k) (κ:=κ) (D:=D) C e B inc n m z tz localSol φ a x ξ.val root char
  obtain ⟨u,hu,pu,au⟩ := transport_geometric_Kummer_root (k:=k) (D:=D) e.toRingHom m
    (j a.val) ξ x (fun h => φ (torsionValue n z tz h.1)) (congrArg (fun y : Sˣ => (y:S)) root) char
  exact ⟨⟨⟨_,div⟩,Units.mk0 u hu,Units.ext pu,au⟩,rfl⟩

theorem stageRoot_conjugate (B : FiniteGaloisIntermediateField D S) (s : Galois D)
    (m : ℕ) (a : Bˣ) (x : Sˣ) (root : x^m = Units.map (algebraMap B S).toMonoidHom a) :
    (Units.map s.toRingHom.toMonoidHom x)^m = Units.map (algebraMap B S).toMonoidHom
      (Units.map (s.restrictNormal B).toRingHom.toMonoidHom a) := by
  rw [← map_pow,root]
  exact Units.ext (AlgEquiv.restrictNormal_commutes s B a.val).symm

end
end Fpt.MilneConstant.ShaTate
