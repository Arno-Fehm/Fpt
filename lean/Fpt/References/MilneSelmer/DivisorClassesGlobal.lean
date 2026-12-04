import Fpt.References.MilneSelmer.DivisorClasses
import Fpt.References.MilneSelmer.GlobalUnits
import Mathlib.NumberTheory.ClassNumber.FunctionField

/-! Finiteness of the square classes with bounded ramification in an
arbitrary finite separable extension of a rational function field. -/

namespace Fpt.MilneSelmer
open IsDedekindDomain Polynomial
noncomputable section

variable (k L : Type*) [Field k] [Finite k] [Field L] [Algebra (RatFunc k) L]
  [FunctionField k L] [Algebra.IsSeparable (RatFunc k) L]
  [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L]

/-- In a global function field the units are finitely generated and the
class group is finite, so only finitely many square classes have even
orders at the finite primes outside a given finite set. -/
theorem finite_affine_evenOutside
    (S : Set (HeightOneSpectrum (FunctionField.ringOfIntegers k L))) (hS : S.Finite) :
    Finite (evenOutside L S) := by
  let : Fintype k := Fintype.ofFinite k
  let : Group.FG (FunctionField.ringOfIntegers k L)ˣ := fg_affine_units k L
  exact finite_evenOutside S hS

end
end Fpt.MilneSelmer
