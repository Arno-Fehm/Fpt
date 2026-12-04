import Fpt.References.MilneConstant.ShaGeometricRealization
import Fpt.References.MilneConstant.ShaKummerPowerClass

/-! Scalar coordinates of arithmetic elliptic monodromy give an additive map into the
torsion of the geometric Picard group. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable {k κ D : Type} [Field k] [CharP k 3] [Finite k] [Field κ] [IsAlgClosed κ]
  [Field D] [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D]
  [FunctionField k D] [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
  (C : Scheme.{0}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
  [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
  [IsProper (C ↘ Spec (.of κ))]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F

/-- The value at each scalar coordinate is represented by its Kummer function and is
independent of that representative. This identifies the arithmetic monodromy as a
single additive map into geometric Picard torsion at each prime-power level. -/
theorem exists_geometricPicardHom
    (e : (Δ) ≃+* F) (c : κ →+* (Δ))
    (constants : ∀ s : κ, e (c s) = (C ↘ Spec (.of κ)).functionFieldConstants s)
    (n m : ℕ) [NeZero m] [NeZero (m : κ)] (ζ : rootsOfUnity m κ) (hζ : IsPrimitiveRoot (ζ:κˣ) m)
    (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range) :
    ∃ H : (JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m) →+
        AddSubgroup.torsionBy (Additive C.Pic) (m:ℤ),
      ∀ (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m) (f : KummerFunction C.div
          (algebraMap F Ω ((C ↘ Spec (.of κ)).functionFieldConstants ((ζ:κˣ):κ)))
          (fun σ => φ (torsionValue n z tz ((geometricCurveMap (k:=k) (D:=D) e.toRingHom).res σ)))),
        H φ = ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C m (NeZero.ne _)
          (QuotientAddGroup.mk' _ f.function) := by
  let U := JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m
  let χ : U →+ (Galois F → ZMod m) :=
    { toFun := fun φ σ => φ (torsionValue n z tz ((geometricCurveMap (k:=k) (D:=D) e.toRingHom).res σ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let i := (algebraMap F Ω).comp (C ↘ Spec (.of κ)).functionFieldConstants
  let ξ := i ((ζ:κˣ):κ)
  have hξ : IsPrimitiveRoot ξ m := (IsPrimitiveRoot.coe_units_iff.mpr hζ).map_of_injective i.injective
  have rep (φ : U) : Nonempty (KummerFunction C.div ξ (χ φ)) := by
    obtain ⟨b,u,div,hu,root,action⟩ :=
      exists_geometric_representative_of_locally_soluble_cocycle (k:=k) (κ:=κ) (D:=D) C e c constants n m ζ hζ z tz localSol φ
    exact ⟨⟨⟨Additive.ofMul b, div⟩, Units.mk0 u hu, Units.ext root, action⟩⟩
  let q := geometricPowerClassHom hξ χ rep
  let P := ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C m (NeZero.ne _)
  refine ⟨P.toAddMonoidHom.comp q, fun φ f => ?_⟩
  exact congrArg P ((Classical.choice (rep φ)).class_eq f)

end
end Fpt.MilneConstant.ShaTate
