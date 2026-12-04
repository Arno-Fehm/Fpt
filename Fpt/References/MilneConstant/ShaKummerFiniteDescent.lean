import Fpt.References.MilneConstant.ShaGeometricKummer
import Fpt.References.MilneConstant.ShaKummerTrace

/-! A finite extension carrying a point of the base curve can be used
for the Jacobian realization. Its degree contributes one denominator
independently of the torsion level. -/
namespace Fpt.MilneConstant.ShaTate
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
noncomputable section
attribute [local instance] Classical.decEq

variable (k : Type) {D : Type} [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "W₀" => constantModel D
local notation "G" => Galois D
local notation "A" => GeometricPoints W₀

/-- It suffices for the multiples of the division points to be rational
over one finite extension for the whole tower. The division points
themselves need not be compatible. -/
theorem levelwise_geometric_Kummer_of_finite_extension
    (realization : ∀ z : tateModule 2 (cocycles G A),
      (∀ (w : AlgebraicCurve.Place k D) (n : ℕ), ∃ P,
        geometricCoboundary ((W₀).map (completionInclusion w)) P =
          (fieldLocalisation W₀ (completionInclusion w)).cocycles (z.1 n)) →
      ∃ (N : Subgroup G) (_ : Finite (G ⧸ N)) (e : ℤ), e ≠ 0 ∧
        ∀ n : ℕ, ∃ P : A, (∀ s : N, s.val • ((2:ℤ)^n • P) = (2:ℤ)^n • P) ∧
          ∀ h : geometricSubgroup k (E := D), e • (z.1 n).1 h.1 = h.1 • P - P) :
    LevelwiseGeometricKummer k (E := D) := by
  intro z localSol
  obtain ⟨N, fin, e, he, P⟩ := realization z localSol
  letI : Finite (G ⧸ N) := fin
  have : (geometricSubgroup k (E := D)).Normal := by
    change (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup.Normal
    rw [← absoluteConstantDegree_ker k D (SeparableClosure D)]
    infer_instance
  refine ⟨(N.index : ℤ) * e, mul_ne_zero (Int.natCast_ne_zero.mpr N.index_ne_zero_of_finite) he, fun n => ?_⟩
  obtain ⟨p, rat, mon⟩ := P n
  have tors (g : G) : (2:ℤ)^n • (e • (z.1 n).val g) = 0 := by
    rw [smul_comm]
    exact (congrArg (fun c : cocycles G A => e • c.val g) (tateModule.pow_zsmul_coe z n)).trans (smul_zero e)
  obtain ⟨Q, fixed, geom⟩ := trace_geometric_division (geometricSubgroup k (E:=D)) N
    (e • z.1 n) ((2:ℤ)^n) tors p rat mon
  exact ⟨Q, (fixed_iff G A _).mpr fixed, fun h => by
    rw [mul_smul, natCast_zsmul]
    exact geom h⟩

end
end Fpt.MilneConstant.ShaTate
