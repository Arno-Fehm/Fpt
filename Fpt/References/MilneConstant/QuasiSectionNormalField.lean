import Fpt.References.MilneConstant.QuasiSectionSeparabilization
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! A finite Galois field for the Frobenius-adjusted generic lift. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
universe u
variable (k F L : Type u) [Field k] [CharP k 3] [Fintype k] [Algebra (ZMod 3) k]
  [Field F] [Algebra k F] [Field L] [Algebra F L] [FiniteDimensional F L]
  [Algebra k L] [IsScalarTower k F L]

theorem exists_even_frobenius_into_finite_galois :
    ∃ (M : FiniteGaloisIntermediateField F (SeparableClosure F)) (n : ℕ)
      (j : L →ₐ[k] M), ∀ a : F,
        j (algebraMap F L a) = algebraMap F M (a ^ 3^(2*n)) := by
  let P := separableClosure F L
  let N := IntermediateField.normalClosure F P (SeparableClosure F)
  let e : P →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let e' : P →ₐ[F] N := (normalClosure.algHomEquiv F P _).symm e
  let M : FiniteGaloisIntermediateField F (SeparableClosure F) := {
    toIntermediateField := N
    finiteDimensional := inferInstance
    isGalois := inferInstance }
  obtain ⟨n,j,h⟩ := exists_even_frobenius_into_separable_part k F L
  let i : P →ₐ[F] M := e'
  refine ⟨M,n,(i.restrictScalars k).comp j,fun a => ?_⟩
  change i (j (algebraMap F L a)) = _
  rw [h,i.commutes]

end
end Fpt.MilneConstant.TateGraph
