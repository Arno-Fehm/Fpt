import Nyll.AlgebraicCurves.FunctionFields.Tsen.AbsoluteModPTwoCocycleOfTsen
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.BoundedExponent
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Strict
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import Mathlib.Data.Nat.Factorization.Induction

/-! # The geometric absolute Galois group in scalar descent

Tsen gives vanishing with bounded torsion coefficients above degree one.
For arbitrary discrete coefficients the strict cohomological dimension bound
and torsion of cohomology give vanishing from degree three onward. -/

open CategoryTheory TauCeti TauCeti.ContCohomology

namespace Fpt.BrauerReciprocity

universe u

section Geometric

variable (C : Type u) [Field C] [IsAlgClosed C] {F : Type u} [Field F] [Algebra C F]
  (x : F) (hx : Transcendental C x)
  (hfin : FiniteDimensional (IntermediateField.adjoin C ({x} : Set F)) F)

include hx hfin

/-- Every prime cohomological dimension of the geometric function field is at most one. -/
theorem geometric_cohomologicalDimensionLE (p : ℕ) (hp : p ≠ 0) :
    CohomologicalDimensionLE.{u} p (Field.absoluteGaloisGroup F) 1 := by
  have : CompactSpace (Field.absoluteGaloisGroup F) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure F/F))
  apply cohomologicalDimensionLE_iff_boundedExponent.2
  intro M _ _ _ _ _ hM i hi
  obtain ⟨e, he⟩ := hM
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  let X := ofDiscreteModule ℤ (Field.absoluteGaloisGroup F) M
  have hz := AlgebraicCurve.absoluteGalois_boundedContinuousModule_isZero_of_tsen
    C x hx hfin X (show Continuous (fun gm : Field.absoluteGaloisGroup F × M ↦ gm.1 • gm.2) from
      continuous_smul) (↑(p ^ e)) (by exact_mod_cast pow_ne_zero e hp)
    (fun m ↦ by exact_mod_cast he m) j
  exact ModuleCat.isZero_iff_subsingleton.mp
    (hz.of_iso (TopRep.continuousModuleHomologyIso _ X (j + 2)).symm)

/-- Degree three (and every higher degree) vanishes for *arbitrary* discrete
geometric coefficients, including the multiplicative group in characteristic three. -/
theorem geometric_subsingleton_cohomology (M : Type u) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [ContinuousSMul (Field.absoluteGaloisGroup F) M] (j : ℕ) :
    Subsingleton (continuousCohomology (j + 3) (ofDiscreteModule ℤ (Field.absoluteGaloisGroup F) M)) := by
  have : CompactSpace (Field.absoluteGaloisGroup F) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure F/F))
  let A := continuousCohomology (j + 3) (ofDiscreteModule ℤ (Field.absoluteGaloisGroup F) M)
  have hinj (n : ℕ) : n ≠ 0 → Function.Injective (fun a : A ↦ n • a) := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one => simp [Function.Injective]
    | prime p hp =>
      exact fun _ ↦ (geometric_cohomologicalDimensionLE C x hx hfin p hp.ne_zero).nsmul_right_injective
        M (by omega)
    | mul a b ha hb =>
      intro hab v w h
      simp only [mul_nsmul] at h
      exact ha (left_ne_zero_of_mul hab) (hb (right_ne_zero_of_mul hab) h)
  have torsion : IsAddTorsion A :=
    TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology (j + 2)
  have hzero (a : A) : a = 0 := by
    obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (torsion a)
    exact hinj n hn.ne' (hna.trans (smul_zero n).symm)
  exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

end Geometric

end Fpt.BrauerReciprocity
