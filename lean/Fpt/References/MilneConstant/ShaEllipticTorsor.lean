import Fpt.References.MilneConstant.ShaKummerPlace
import Fpt.References.MilneConstant.ShaClosedPointOrder
import Fpt.References.MilneConstant.ShaKummerGenericRoot
import Fpt.References.MilneConstant.ShaExtDivisorRealization

/-! Realization of arithmetic elliptic Kummer characters by finite étale torsors
on the whole geometric curve. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {k κ D : Type} [Field k] [CharP k 3] [Finite k] [Field κ] [IsAlgClosed κ]
  [Field D] [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D]
  [FunctionField k D] [Algebra k (SeparableClosure D)]
  (C : Scheme.{0}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
  [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
  [Algebra k C.functionField] [Algebra D C.functionField]
  [IsScalarTower k D C.functionField] [Algebra.IsIntegral D C.functionField]
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "j" => canonicalLocalMap (constantModel D) (algebraMap D F)

/-- Every scalar Kummer representative defined over a finite field of definition of
a locally soluble elliptic cocycle extends over the whole geometric curve. The generic
character of the extending torsor equals the original scalar character pointwise. -/
theorem exists_torsor_of_elliptic_Kummer (n m : ℕ) [NeZero m] [NeZero (m : κ)]
    (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (localSol : ∀ w : AlgebraicCurve.Place k D,
      (fieldLocalisation (constantModel D) (completionInclusion w)).cocycles z ∈
        (geometricCoboundary ((constantModel D).map (completionInclusion w))).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (ζ : rootsOfUnity m κ) (hζ : IsPrimitiveRoot (ζ:κˣ) m)
    (a : Dˣ) (x : (SeparableClosure D)ˣ) (ζD : SeparableClosure D)
    (ζmap : (j).lift ζD = algebraMap F Ω ((C ↘ Spec (.of κ)).functionFieldConstants ((ζ:κˣ):κ)))
    (root : x^m = Units.map (algebraMap D (SeparableClosure D)).toMonoidHom a)
    (character : ∀ h : (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup,
      h.1 (x:SeparableClosure D) = ζD ^ (φ (torsionValue n z tz h.1)).val * (x:SeparableClosure D)) :
    ∃ T : EtaleTorsor (ULift.{1} (ZMod m)) C, ∀ σ : Galois F,
      T.galoisCharacter (𝟙 C) σ = φ (torsionValue n z tz ((j).res σ)) := by
  let i := (C ↘ Spec (.of κ)).functionFieldConstants
  let f := Units.map (algebraMap D F).toMonoidHom a
  have div := ShaExt.divisibleDivisor_of_arithmetic_orders (κ:=κ) C m a
    (global_elliptic_Kummer_ord n m z tz localSol φ a x ζD root character)
  obtain ⟨T, y, hy, rooty, actiony⟩ :=
    (ShaExt.exists_global_torsor_iff_divisibleDivisor C ζ hζ (Additive.ofMul f)).2 div
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  refine ⟨T, fun σ => ?_⟩
  let g : (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup :=
    ⟨(j).res σ, generic_restriction_mem_geometric (k:=k) i j σ⟩
  let u := (j).lift (x:SeparableClosure D)
  have hu : u ≠ 0 := by simpa only [u, map_zero] using (j).lift.injective.ne x.ne_zero
  have hp : u^m = algebraMap F Ω (f:F) := by
    change ((j).lift (x:SeparableClosure D))^m = _
    rw [← map_pow, show (x:SeparableClosure D)^m = algebraMap D (SeparableClosure D) (a:D) from
      congrArg (fun t : (SeparableClosure D)ˣ => (t:SeparableClosure D)) root]
    exact canonicalLocalMap_base _ _ _
  have hσ : σ u = algebraMap F Ω (i ((ζ:κˣ):κ)) ^ (φ (torsionValue n z tz ((j).res σ))).val * u := by
    rw [show σ u = (j).lift (g.1 (x:SeparableClosure D)) from ((j).intertwines σ _).symm,
      character g, map_mul, map_pow, ζmap]
  exact root_character_unique ((IsPrimitiveRoot.coe_units_iff.mpr hζ).map_of_injective i.injective)
    hy hu (rooty.symm.trans hp.symm) σ _ _ (actiony σ) hσ

end
end Fpt.MilneConstant.ShaTate
