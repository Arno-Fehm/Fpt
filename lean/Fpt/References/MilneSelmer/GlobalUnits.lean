import Fpt.References.MilneSelmer.GlobalUnitsConstants
import Fpt.References.MilneSelmer.GlobalUnitsGroup
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! Finite generation of the units on an affine function field over a finite
field. Only the finitely many valuations over infinity can distinguish
a unit from a full constant. -/

namespace Fpt.MilneSelmer
noncomputable section
open IsDedekindDomain Polynomial IsLocalRing
attribute [local instance] Classical.decEq

/-- In an integral extension of a local domain, every height-one prime of a
Dedekind domain lies over the maximal ideal. Hence there are only finitely many. -/
private theorem finite_infinity_primes (R B : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B] [Module.IsTorsionFree R B] :
    Finite (HeightOneSpectrum B) := by
  let j (p : HeightOneSpectrum B) : (maximalIdeal R).primesOver B :=
    ⟨p.asIdeal,p.isPrime,⟨(eq_maximalIdeal (Ideal.IsMaximal.under (A:=R) (P:=p.asIdeal))).symm⟩⟩
  exact Finite.of_injective j (fun _ _ h => HeightOneSpectrum.ext (congrArg Subtype.val h))

variable (k L : Type*) [Field k] [Finite k] [Field L] [Algebra (RatFunc k) L]
  [FunctionField k L] [Algebra.IsSeparable (RatFunc k) L]
  [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L]

/-- The units of the integral closure of k[T] in a finite separable extension
of k(T) form a finitely generated group. -/
theorem fg_affine_units : Group.FG (FunctionField.ringOfIntegers k L)ˣ := by
  let K := RatFunc k
  let R := InfinityRing k
  let A := FunctionField.ringOfIntegers k L
  letI : Algebra R L := ((algebraMap K L).comp (InfinityRing k).subtype).toAlgebra
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  let B := integralClosure R L
  letI : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain R K L B
  letI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    intro x y he
    apply Subtype.ext
    apply (algebraMap K L).injective
    exact congrArg (fun t : B => (t : L)) he)
  letI : Finite (HeightOneSpectrum B) := finite_infinity_primes R B
  let i : Aˣ →* Lˣ := Units.map (algebraMap A L)
  let d : Aˣ →* (HeightOneSpectrum B → Multiplicative ℤ) :=
    MonoidHom.pi fun p => p.valuationOfNeZero.comp i
  have hB (u : d.ker) : IsIntegral R (i u.val : L) := by
    obtain ⟨b,hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=B) L (i u.val : L) (by
      intro p
      have h : p.valuationOfNeZero (i u.val) = 1 := congrFun (show d u.val = 1 from u.property) p
      rw [← p.valuationOfNeZero_eq,h]; rfl)
    rw [← hb]
    exact b.property
  letI : Finite (algebraicClosure k L) := finite_full_constants_separable
  let j (u : d.ker) : algebraicClosure k L := ⟨i u.val,
    mem_algebraicClosure_iff'.mpr (integral_of_affine_and_infinity _ u.val.val.property (hB u))⟩
  letI : Finite d.ker := Finite.of_injective j (by
    intro x y he
    have h : (i x.val : L) = (i y.val : L) := congrArg (fun z : algebraicClosure k L => (z : L)) he
    exact Subtype.ext (Units.ext (Subtype.ext h)))
  exact fg_of_finite_valuation_kernel d

/-- In particular, global integral units have finitely many square classes. -/
theorem finite_affine_unit_squareClasses :
    Finite (MilneLocalEuler.modSquares (FunctionField.ringOfIntegers k L)ˣ) := by
  letI := fg_affine_units k L
  exact finite_modSquares_of_fg

end
end Fpt.MilneSelmer
