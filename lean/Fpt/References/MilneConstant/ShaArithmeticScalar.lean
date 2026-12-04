import Fpt.References.MilneConstant.ShaKummerHilbert
import Fpt.References.MilneConstant.ShaLocalCharacter
import Fpt.References.MilneConstant.ShaTorsionConstants
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantTower

/-! Scalar representatives of arithmetic torsion cocycles descend to finite constant stages. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable {k D : Type} [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra k (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S

/-- Every additive coordinate on the elliptic torsion is a genuine continuous
character on the geometric subgroup, with pointwise value given by the cocycle. -/
def geometricScalar (n m : ℕ) (z : cocycles (Galois D) (GeometricPoints (constantModel D)))
    (tz : (2:ℤ)^n • z = 0) (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m) :
    (Δ).fixingSubgroup →ₜ* Multiplicative (ZMod m) where
  toFun g := Multiplicative.ofAdd (φ (torsionValue n z tz g.1))
  map_one' := by
    change φ (torsionValue n z tz 1) = 0
    have h := z.2.2 1 1
    simp only [one_mul, one_smul] at h
    have v : torsionValue n z tz 1 = 0 := Subtype.ext (add_eq_left.mp h.symm)
    rw [v, map_zero]
  map_mul' g h := by
    change φ (torsionValue n z tz (g.1*h.1)) = φ (torsionValue n z tz g.1) + φ (torsionValue n z tz h.1)
    rw [← map_add]
    apply congrArg φ
    apply Subtype.ext
    have : CharP S 3 := charP_of_injective_algebraMap (algebraMap k S).injective 3
    exact (z.2.2 g.1 h.1).trans (congrArg (fun p => z.1 g.1 + p)
      (geometricSubgroup_fixes_torsion k (E:=D) g n _ (torsionValue n z tz h.1).2))
  continuous_toFun := by
    apply Continuous.comp (g:=fun t : JacobianTate.torsion (GeometricPoints (constantModel D)) n =>
      Multiplicative.ofAdd (φ t)) continuous_of_discreteTopology
    exact (z.2.1.comp continuous_subtype_val).subtype_mk _

/-- Hilbert 90 represents every geometric scalar coordinate by a Kummer root. Its
`m`-th power lies in a single finite constant field extension of the arithmetic field. -/
theorem exists_finite_constant_Kummer_representative [Algebra (RatFunc k) D]
    [IsScalarTower k (RatFunc k) D] [FunctionField k D] [IsScalarTower k D S]
    (n m : ℕ) [NeZero m] (z : cocycles (Galois D) (GeometricPoints (constantModel D)))
    (tz : (2:ℤ)^n • z = 0) (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (ζ : (Δ)ˣ) (hz : IsPrimitiveRoot ζ m) :
    ∃ (d : ℕ+) (a : (fullConstantDegreeStage k D S (d:ℕ))ˣ) (x : Sˣ),
      x^m = Units.map (algebraMap (fullConstantDegreeStage k D S (d:ℕ)) S).toMonoidHom a ∧
      ∀ h : (Δ).fixingSubgroup,
        h.1 (x:S) = ζ.val.val ^ (φ (torsionValue n z tz h.1)).val * (x:S) := by
  let e := MilneLocalEuler.Shapiro.fixingGaloisEquiv (Δ)
  let ψ : Gal(S/Δ) →ₜ* (Δ).fixingSubgroup := ⟨e.symm.toMonoidHom, e.symm.continuous⟩
  let χ := (geometricScalar (k:=k) n m z tz φ).comp ψ
  obtain ⟨x, b, hr, hc⟩ := exists_scalar_Kummer_root ζ hz χ
  obtain ⟨d, hd⟩ := (mem_geometricConstantExtension_iff k D S b.val.val).1 b.val.2
  let B := fullConstantDegreeStage k D S (d:ℕ)
  let a : Bˣ := Units.mk0 ⟨b.val.val, hd⟩ (fun he => b.ne_zero (Subtype.ext (congrArg (fun y : B => (y:S)) he)))
  refine ⟨d, a, x, hr.trans (Units.ext rfl), fun h => ?_⟩
  have val := hc (e h)
  change h.1 (x:S) = ζ.val.val ^ ((geometricScalar (k:=k) n m z tz φ) (e.symm (e h))).toAdd.val * (x:S) at val
  rwa [e.symm_apply_apply] at val

end
end Fpt.MilneConstant.ShaTate
