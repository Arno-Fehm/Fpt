import Fpt.References.MilneConstant.ShaConstantModelComparisonRoots
import WeilConjectures.Mathlib.AlgebraicGeometry.OrderOfVanishing

/-! Simultaneous geometric Kummer representatives for an arithmetic
coordinate and its Galois conjugate, with their actual rational functions
related by the pullback on the supplied geometric curve. -/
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

include curve smooth in
theorem geometricKummer_pullback_pair (e : (Δ) ≃+* F) (s : Galois D) (τ : (Δ) ≃+* (Δ)) (γ : C ≅ C)
    (hs : ∀ y : Δ, (τ y : S) = s (y:S))
    (hγ : ∀ y : Δ, e (τ y) = γ.hom.functionFieldIso.hom.hom (e y))
    (n m : ℕ) [NeZero m] (ξ : (Δ)ˣ) (prim : IsPrimitiveRoot ξ m)
    (z : cocycles (Galois D) A) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion A n →+ ZMod m) :
    let χ (ψ : JacobianTate.torsion A n →+ ZMod m) (g : Galois F) :=
      ψ (torsionValue n z tz ((geometricCurveMap (k:=k) (D:=D) e.toRingHom).res g))
    ∃ (f : KummerFunction C.div (algebraMap F Ω (e ξ.val)) (χ φ))
      (g : KummerFunction C.div (algebraMap F Ω (e (τ ξ.val))) (χ (conjugateCoordinate n m s φ))),
      g.function.val = Additive.ofMul (Units.map γ.hom.functionFieldIso.hom.hom.toMonoidHom f.function.val.toMul) := by
  obtain ⟨l,a,x,p,act⟩ := exists_finite_constant_Kummer_representative (k:=k) n m z tz φ ξ prim
  let B := fullConstantDegreeStage k D S (l:ℕ)
  have inc : B.toIntermediateField ≤ Δ := fun y hy => (mem_geometricConstantExtension_iff k D S y).2 ⟨l,hy⟩
  let j := IntermediateField.inclusion inc
  let sb := s.restrictNormal B
  let a' := Units.map sb.toRingHom.toMonoidHom a
  let x' := Units.map s.toRingHom.toMonoidHom x
  let ψ := conjugateCoordinate n m s φ
  have act' (h : (Δ).fixingSubgroup) :
      h.1 (x':S) = (τ ξ.val : S)^(ψ (torsionValue n z tz h.1)).val * (x':S) := by
    rw [hs]
    exact scalar_Kummer_conjugation (k:=k) n z tz m φ x.val ξ.val.val act s h
  obtain ⟨f,hf⟩ := stageKummerFunction (k:=k) (κ:=κ) C e B inc n m z tz localSol φ a x ξ.val p act
  obtain ⟨g,hg⟩ := stageKummerFunction (k:=k) (κ:=κ) C e B inc n m z tz localSol ψ a' x' (τ ξ.val)
    (stageRoot_conjugate B s m a x p) act'
  refine ⟨f,g,?_⟩
  rw [hg,hf]
  apply congrArg Additive.ofMul
  apply Units.ext
  change e (j (sb a.val)) = γ.hom.functionFieldIso.hom.hom (e (j a.val))
  apply Eq.trans _ (hγ (j a.val))
  exact congrArg e (Subtype.ext ((AlgEquiv.restrictNormal_commutes s B a.val).trans (hs (j a.val)).symm))

end
end Fpt.MilneConstant.ShaTate
