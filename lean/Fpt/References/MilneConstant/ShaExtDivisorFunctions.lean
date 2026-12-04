import Fpt.References.MilneConstant.ShaExtDivisorClasses
import Fpt.References.MilneConstant.ShaExtGeometricKummer

/-! Power classes with everywhere divisible valuation on the geometric curve. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry
open DivisorClasses
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] (C : Scheme.{u}) [C.Over (Spec (.of K))]
  [IsIntegral C] [IsNoetherian C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [IsProper (C ↘ Spec (.of K))]

/-- Divisibility of the divisor is exactly the local condition at each closed point. -/
theorem mem_divisibleDivisor_iff_valuation (m : ℕ) (f : Additive C.functionFieldˣ) :
    f ∈ divisibleDivisor C.div m ↔
      ∀ P : closedPoints C, (m : ℤ) ∣ C.ord (f.toMul : C.functionField) P := by
  rw [mem_divisibleDivisor]
  constructor
  · rintro ⟨D, hD⟩ P
    exact ⟨D P, by simpa [nsmul_eq_mul] using (congrArg (fun E : C.Divisor => E P) hD).symm⟩
  · intro h
    refine ⟨(C.div f).mapRange (fun z : ℤ => z / m) (Int.zero_ediv _), ?_⟩
    ext P
    simpa [nsmul_eq_mul] using Int.mul_ediv_cancel' (h P)

/-- A function of order zero at every closed point is a global unit. Over algebraically
closed constants every such unit is an `m`th power, for `m` prime to the characteristic. -/
theorem power_of_divisor_zero (m : ℕ) (hm : (m : K) ≠ 0) (f : Additive C.functionFieldˣ)
    (hf : C.div f = 0) : ∃ b : Additive C.functionFieldˣ, m • b = f := by
  have ho (x : C) (_ : x ∈ (⊤ : C.Opens)) : C.ord (f.toMul : C.functionField) x = 0 := by
    by_contra hn
    exact hn (congrArg (fun D : C.Divisor => D ⟨x, Scheme.isClosed_of_ord_ne_zero K hn⟩) hf)
  have : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  obtain ⟨s, hs, hs'⟩ := Scheme.exists_isUnit_germToFunctionField_eq_of_ord_eq_zero
    (C ↘ Spec (.of K)) f.toMul.ne_zero ho
  let := (Scheme.globalSectionsRingHom K (X := C)).toAlgebra
  have : Module.Finite K Γ(C, ⊤) := Scheme.finite_globalSectionsRingHom_of_isProper
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_eq_of_finite (A := Γ(C, ⊤)) hm hs.unit
  let j := Units.map (C.germToFunctionField ⊤).hom.toMonoidHom
  refine ⟨Additive.ofMul (j b), ?_⟩
  apply Additive.toMul.injective
  change (j b) ^ m = f.toMul
  rw [← map_pow, hb]
  apply Units.ext
  exact (congrArg (C.germToFunctionField ⊤) hs.unit_spec).trans hs'

/-- `m`-power classes of geometric functions with everywhere divisible order. -/
abbrev geometricUnramifiedPowers (m : ℕ) :=
  divisibleDivisor C.div m ⧸ (power C.div m).range

/-- The divisor construction sends unramified function classes to torsion in the Picard group.
In particular there are no constant classes left in the kernel over geometric constants. -/
def geometricUnramifiedPowersEquivPic [IsCurve (C ↘ Spec (.of K))] (m : ℕ) (hm : (m : K) ≠ 0) :
    geometricUnramifiedPowers C m ≃+ AddSubgroup.torsionBy (Additive C.Pic) (m : ℤ) :=
  (powerClassesEquiv C.div m (nsmul_right_injective (fun h => hm (by simp [h])))
    (power_of_divisor_zero C m hm)).trans
      (AddSubgroup.torsionByCongr (Scheme.exists_divisorClassGroup_addEquiv_pic (k := K) (C := C)).choose _)

/-- Unramified power classes of rational functions realize the geometric Kummer group. -/
def geometricUnramifiedPowersEquivHOne [IsCurve (C ↘ Spec (.of K))] (m : ℕ) (hm : (m : K) ≠ 0) :
    geometricUnramifiedPowers C m ≃+ Sheaf.H (C.rootsOfUnitySheaf m) 1 :=
  (geometricUnramifiedPowersEquivPic C m hm).trans (Scheme.kummerTorsionEquiv m hm).symm

end
end Fpt.MilneConstant.ShaExt
