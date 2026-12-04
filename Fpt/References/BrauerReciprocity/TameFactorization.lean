import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-! Constants and monic irreducible polynomials generate the units of
the rational function field, with arbitrary positive and negative powers. -/

namespace Fpt.BrauerReciprocity
open Polynomial UniqueFactorizationMonoid
noncomputable section
variable {k : Type*} [Field k]
abbrev ClosedPoint (k : Type*) [Field k] := {p : k[X] // Irreducible p ∧ p.Monic}
abbrev Generator (k : Type*) [Field k] := kˣ ⊕ ClosedPoint k
abbrev Factors (k : Type*) [Field k] := Generator k →₀ ℤ

def primeUnit (p : ClosedPoint k) : (RatFunc k)ˣ :=
  Units.mk0 _ (RatFunc.algebraMap_ne_zero p.property.1.ne_zero)

def genUnit : Generator k → (RatFunc k)ˣ
  | .inl a => Units.map (algebraMap k (RatFunc k)).toMonoidHom a
  | .inr p => primeUnit p

def extendGenerators {I A : Type*} [AddCommGroup A] (f : I → A) : (I →₀ ℤ) →+ A :=
  Finsupp.liftAddHom fun i => {
    toFun := fun n => n • f i
    map_zero' := zero_zsmul _
    map_add' := fun a b => add_zsmul (f i) a b }

@[simp] theorem extendGenerators_single {I A : Type*} [AddCommGroup A] (f : I → A) (i : I) (n : ℤ) :
    extendGenerators f (Finsupp.single i n) = n • f i := by
  classical
  simp [extendGenerators]

def evaluateFactors : Factors k →+ Additive (RatFunc k)ˣ :=
  extendGenerators fun g => Additive.ofMul (genUnit g)

theorem evaluateFactors_surjective : Function.Surjective (evaluateFactors (k:=k)) := by
  classical
  let e := evaluateFactors (k:=k)
  let H : Submonoid (RatFunc k) := {
    carrier := {z | ∃ A, ((e A).toMul : RatFunc k) = z}
    one_mem' := ⟨0, by rw [e.map_zero]; rfl⟩
    mul_mem' := by
      rintro u v ⟨A,rfl⟩ ⟨B,rfl⟩
      exact ⟨A+B, by rw [e.map_add]; rfl⟩ }
  have gen (g : Generator k) : (genUnit g : RatFunc k) ∈ H := by
    refine ⟨Finsupp.single g 1, ?_⟩
    exact congrArg (fun x : Additive (RatFunc k)ˣ => (x.toMul : RatFunc k))
      ((extendGenerators_single _ g 1).trans (one_zsmul _))
  have poly (p : k[X]) (hp : p≠0) : algebraMap k[X] (RatFunc k) p ∈ H := by
    let m := normalizedFactors p
    have hc : algebraMap k[X] (RatFunc k) (C p.leadingCoeff) ∈ H :=
      gen (.inl (Units.mk0 _ (leadingCoeff_ne_zero.mpr hp)))
    have hm : (m.map (algebraMap k[X] (RatFunc k))).prod ∈ H := by
      apply H.multiset_prod_mem
      intro r hr
      obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hr
      have h := (Polynomial.mem_normalizedFactors_iff hp).mp hq
      exact gen (.inr ⟨q,h.1,h.2.1⟩)
    rw [←leadingCoeff_mul_prod_normalizedFactors p,map_mul,map_multiset_prod]
    exact H.mul_mem hc hm
  intro u
  let z : RatFunc k := u.toMul
  obtain ⟨A,ha⟩ := poly z.num (RatFunc.num_ne_zero u.toMul.ne_zero)
  obtain ⟨B,hb⟩ := poly z.denom (RatFunc.denom_ne_zero z)
  refine ⟨A-B, ?_⟩
  change e (A-B)=u
  rw [map_sub]
  apply Additive.toMul.injective
  apply Units.ext
  change (((e A).toMul / (e B).toMul : (RatFunc k)ˣ) : RatFunc k)=z
  rw [Units.val_div_eq_div_val]
  exact (congrArg₂ (· / ·) ha hb).trans (RatFunc.num_div_denom z)

end
end Fpt.BrauerReciprocity
