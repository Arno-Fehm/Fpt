import Fpt.Section03.General.CompletedPlace
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Jacobson.Ring

/-! Reduction of integral polynomial coefficients at a finite place, lifting
a simple residual root into the actual completion, and the square criterion
at a place of odd residue characteristic. -/

namespace Fpt.CompletedPlace
open Polynomial
noncomputable section

variable {k : Type} [Field k]

def polynomialMap (P : Place k) : k[X] →+* FieldAt P :=
  (inclusion P).comp (algebraMap k[X] (RatFunc k))

theorem polynomialMap_injective (P : Place k) : Function.Injective (polynomialMap P) :=
  (inclusion P).injective.comp (RatFunc.algebraMap_injective k)

abbrev FinitePlace (k : Type) [Field k] := IsDedekindDomain.HeightOneSpectrum k[X]

def integralMap (ν : FinitePlace k) : k[X] →+* integers (FieldAt (some ν : Place k)) :=
  let f := polynomialMap (some ν : Place k)
  { toFun := fun a => ⟨f a,by
      change Valued.v (inclusion (some ν) (algebraMap k[X] (RatFunc k) a)) ≤ 1
      rw [value_inclusion]
      exact ν.valuation_le_one a⟩
    map_zero' := Subtype.ext f.map_zero
    map_one' := Subtype.ext f.map_one
    map_add' := fun x y => Subtype.ext (f.map_add x y)
    map_mul' := fun x y => Subtype.ext (f.map_mul x y) }

theorem finite_residue [Finite k] (ν : FinitePlace k) : Finite (k[X] ⧸ ν.asIdeal) := by
  let := Ideal.Quotient.field ν.asIdeal
  let := finite_of_finite_type_of_isJacobsonRing k (k[X] ⧸ ν.asIdeal)
  exact Finite.of_equiv _ (Module.finBasis k (k[X] ⧸ ν.asIdeal)).equivFun.symm.toEquiv

theorem value_poly_small (ν : FinitePlace k) (a : k[X]) :
    Valued.v (polynomialMap (some ν : Place k) a)<1 ↔ Ideal.Quotient.mk ν.asIdeal a=0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change Valued.v (inclusion (some ν) (algebraMap k[X] (RatFunc k) a)) < 1 ↔ _
  rw [value_inclusion]
  exact ν.valuation_lt_one_iff_mem a

theorem value_poly_unit (ν : FinitePlace k) (a : k[X]) :
    Valued.v (polynomialMap (some ν : Place k) a)=1 ↔ Ideal.Quotient.mk ν.asIdeal a≠0 := by
  change _ ↔ ¬ Ideal.Quotient.mk ν.asIdeal a=0
  rw [← value_poly_small,not_lt]
  have h := (integralMap ν a).property
  exact ⟨fun e => e.ge,fun e => le_antisymm h e⟩

theorem finite_hensel (ν : FinitePlace k) (f : Polynomial k[X]) (hf : f.Monic) (r : k[X])
    (hres : Ideal.Quotient.mk ν.asIdeal (f.eval r)=0)
    (hder : Ideal.Quotient.mk ν.asIdeal (f.derivative.eval r)≠0) :
    ∃ x : FieldAt (some ν : Place k), f.eval₂ (polynomialMap (some ν)) x = 0 ∧
      Valued.v (x - polynomialMap (some ν) r)<1 := by
  let P : Place k := some ν
  let j := integralMap ν
  let f' := f.map j
  have hs : Valued.v (((f'.eval (j r) : integers (FieldAt P))) : FieldAt P)<1 := by
    rw [show f'=f.map j by rfl,eval_map_apply]
    exact (value_poly_small ν _).mpr hres
  have hd : Valued.v (((f'.derivative.eval (j r) : integers (FieldAt P))) : FieldAt P)=1 := by
    rw [show f'=f.map j by rfl,derivative_map,eval_map_apply]
    exact (value_poly_unit ν _).mpr hder
  obtain ⟨x,hx,hnear⟩ := hensel (FieldAt P) (uniformizer P) f' (hf.map _) (j r) hs hd
  refine ⟨x,?_,hnear⟩
  change f.eval₂ ((integers (FieldAt P)).subtype.comp j) (x : FieldAt P)=0
  rw [← eval₂_map]
  change f'.eval₂ (integers (FieldAt P)).subtype ((integers (FieldAt P)).subtype x)=0
  rw [eval₂_at_apply]
  change (integers (FieldAt P)).subtype (f'.eval x) = 0
  rw [hx,map_zero]

/-- In residue characteristic three, 1 plus an element of the maximal
ideal is a square, including at the place at infinity. -/
theorem square_one_add [CharP k 3] (P : Place k) (t : FieldAt P) (ht : Valued.v t<1) :
    ∃ y : FieldAt P, y^2=1+t := by
  let K := FieldAt P
  let O := integers K
  let v : Valuation K Γ := Valued.v
  let a : O := ⟨t,ht.le⟩
  let f : O[X] := X^2 - C (1+a)
  have htwo : (2 : K) = -1 := by
    have h3 : (3 : K) = 0 := by
      calc (3 : K) = inclusion P (3 : RatFunc k) := (map_ofNat _ 3).symm
           _ = inclusion P 0 := congrArg _ (CharP.cast_eq_zero (RatFunc k) 3)
           _ = 0 := map_zero _
    linear_combination h3
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have hs : v ((f.eval 1 : O) : K)<1 := by simpa [f,a,v] using ht
  have hd : v ((f.derivative.eval 1 : O) : K)=1 := by
    simp [f]
    rw [show (1:K)+1=2 by norm_num, htwo, v.map_neg, map_one]
  obtain ⟨y,hy,_⟩ := hensel K (uniformizer P) f hf 1 hs hd
  have h : y^2=1+a := sub_eq_zero.mp (by simpa [f,Polynomial.IsRoot] using hy)
  exact ⟨y,congrArg Subtype.val h⟩

end
end Fpt.CompletedPlace
