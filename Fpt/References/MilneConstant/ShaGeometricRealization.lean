import Fpt.References.MilneConstant.ShaArithmeticScalar
import Fpt.References.MilneConstant.ShaConstantStageDivisor
import Fpt.References.MilneConstant.ShaGeometricRestriction
import Fpt.References.MilneConstant.ShaClosedPointOrder
import Fpt.References.MilneConstant.ShaExtDivisorRealization

/-! The monodromy of every locally soluble elliptic torsion cocycle is unramified
on the proper geometric curve. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField IntermediateField
attribute [local instance] Classical.decEq
set_option maxHeartbeats 90000
set_option synthInstance.maxHeartbeats 4500

variable {k κ D : Type} [Field k] [CharP k 3] [Finite k] [Field κ] [IsAlgClosed κ]
  [Field D] [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D]
  [FunctionField k D] [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
  (C : Scheme.{0}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
  [curve : IsCurve (C ↘ Spec (.of κ))] [smooth : SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F

include curve smooth in
/-- The Kummer function of each scalar coordinate has everywhere divisible divisor
on the geometric curve, and a chosen generic root realizes the given cocycle. -/
theorem exists_geometric_representative_of_locally_soluble_cocycle
    (e : (Δ) ≃+* F) (c : κ →+* (Δ))
    (constants : ∀ s : κ, e (c s) = (C ↘ Spec (.of κ)).functionFieldConstants s)
    (n m : ℕ) [NeZero m] [NeZero (m : κ)] (ζ : rootsOfUnity m κ) (hζ : IsPrimitiveRoot (ζ:κˣ) m)
    (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m) :
    ∃ (b : Fˣ) (u : Ω), Additive.ofMul b ∈ ShaExt.DivisorClasses.divisibleDivisor C.div m ∧
      u ≠ 0 ∧ u^m = algebraMap F Ω (b:F) ∧ ∀ σ : Galois F,
      σ u = algebraMap F Ω ((C ↘ Spec (.of κ)).functionFieldConstants ((ζ:κˣ):κ)) ^
        (φ (torsionValue n z tz ((geometricCurveMap (k:=k) (D:=D) e.toRingHom).res σ))).val * u := by
  let ξ : (Δ)ˣ := Units.map c.toMonoidHom (ζ:κˣ)
  have hξ : IsPrimitiveRoot ξ m := hζ.map_of_injective (f:=Units.map c.toMonoidHom) (Units.map_injective c.injective)
  obtain ⟨d, a, x, root, char⟩ :=
    exists_finite_constant_Kummer_representative (k:=k) n m z tz φ ξ hξ
  let B : FiniteGaloisIntermediateField D S := fullConstantDegreeStage k D S (d:ℕ)
  have inc : B.toIntermediateField ≤ Δ := fun y hy =>
    (mem_geometricConstantExtension_iff k D S y).2 ⟨d,hy⟩
  let inclusion := IntermediateField.inclusion inc
  let b : Fˣ := Units.map (e.toRingHom.comp inclusion.toRingHom).toMonoidHom a
  have div := stage_function_divisor (k:=k) (κ:=κ) (D:=D) C e B inc n m z tz localSol φ a x ξ.val.val root char
  obtain ⟨u,hu,rootu,actionu⟩ := transport_geometric_Kummer_root (k:=k) (D:=D) e.toRingHom m
    (inclusion a.val) ξ.val x (fun h => φ (torsionValue n z tz h.1))
    (congrArg (fun t : Sˣ => (t:S)) root) char
  have hconstant : e.toRingHom ξ.val = (C ↘ Spec (.of κ)).functionFieldConstants ((ζ:κˣ):κ) :=
    constants ((ζ:κˣ):κ)
  refine ⟨b, u, div, hu, rootu, fun σ => ?_⟩
  rw [← hconstant]
  exact actionu σ

include curve smooth in
/-- Every scalar coordinate of the geometric monodromy of a locally soluble
elliptic torsion cocycle is the generic character of a finite étale torsor on
the whole curve. The field and constant embeddings come from the geometric curve model. -/
theorem exists_torsor_of_locally_soluble_cocycle
    (e : (Δ) ≃+* F) (c : κ →+* (Δ))
    (constants : ∀ s : κ, e (c s) = (C ↘ Spec (.of κ)).functionFieldConstants s)
    (n m : ℕ) [NeZero m] [NeZero (m : κ)] (ζ : rootsOfUnity m κ) (hζ : IsPrimitiveRoot (ζ:κˣ) m)
    (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m) :
    ∃ T : EtaleTorsor (ULift.{1} (ZMod m)) C, ∀ σ : Galois F,
      T.galoisCharacter (𝟙 C) σ = φ (torsionValue n z tz ((geometricCurveMap (k:=k) (D:=D) e.toRingHom).res σ)) := by
  obtain ⟨b,u,div,hu,rootu,actionu⟩ := exists_geometric_representative_of_locally_soluble_cocycle (k:=k) (D:=D) (κ:=κ)
    C e c constants n m ζ hζ z tz localSol φ
  obtain ⟨T,y,hy,rooty,actiony⟩ :=
    (ShaExt.exists_global_torsor_iff_divisibleDivisor C ζ hζ (Additive.ofMul b)).2 div
  let i := (C ↘ Spec (.of κ)).functionFieldConstants
  refine ⟨T, fun σ => ?_⟩
  exact root_character_unique ((IsPrimitiveRoot.coe_units_iff.mpr hζ).map_of_injective i.injective)
    hy hu (rooty.symm.trans rootu.symm) σ _ _ (actiony σ) (actionu σ)

end
end Fpt.MilneConstant.ShaTate
