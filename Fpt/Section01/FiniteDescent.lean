import Fpt.Language
import Fpt.Section01.Notation
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Finite descent in a rational function field. The same finite constant field
contains the parameters, all existential witnesses, and any specified extra
polynomial coefficients. This is the directed-union argument of §1.1. -/

namespace Fpt
open Polynomial
open scoped nonZeroDivisors
noncomputable section

variable {k L : Type*} [Field k] [Field L]

/-- Extend a coefficient embedding, keeping the variable fixed. -/
def liftConstants (i : k →+* L) : RatFunc k →+* RatFunc L :=
  RatFunc.liftRingHom ((algebraMap (Polynomial L) (RatFunc L)).comp (mapRingHom i)) (by
    intro f hf
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff i.injective).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hf)))

@[simp] theorem liftConstants_poly (i : k →+* L) (f : Polynomial k) :
    liftConstants i (algebraMap (Polynomial k) (RatFunc k) f) =
      algebraMap (Polynomial L) (RatFunc L) (f.map i) := by
  simp [liftConstants]

@[simp] theorem liftConstants_C (i : k →+* L) (a : k) :
    liftConstants i (RatFunc.C a) = RatFunc.C (i a) := by
  rw [← RatFunc.algebraMap_C, liftConstants_poly, Polynomial.map_C, RatFunc.algebraMap_C]

@[simp] theorem liftConstants_X (i : k →+* L) :
    liftConstants i RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, liftConstants_poly, Polynomial.map_X, RatFunc.algebraMap_X]

theorem liftConstants_aeval (i : k →+* L) (u : RatFunc k) (f : Polynomial k) :
    liftConstants i (aeval u f) = aeval (liftConstants i u) (f.map i) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp [Polynomial.aeval_monomial]

theorem InPolyRing.map {x u : RatFunc k} (hx : InPolyRing x u) (i : k →+* L) :
    InPolyRing (liftConstants i x) (liftConstants i u) := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨f.map i, (liftConstants_aeval i u f).symm⟩

variable (k) [Algebra k L]

private theorem polynomial_lift (E : IntermediateField k L) (f : Polynomial L)
    (h : ∀ a ∈ f.coeffs, a ∈ E) :
    ∃ g : Polynomial E, g.map E.val.toRingHom = f := by
  apply (Polynomial.mem_lifts f).mp
  apply (Polynomial.lifts_iff_coeffs_subset_range _).mpr
  intro a ha
  exact ⟨⟨a, h a ha⟩, rfl⟩

/-- Descent of a finite family of rational functions and polynomial coefficients. -/
theorem finiteStage [Finite k] [Algebra.IsAlgebraic k L] {ι : Type*} [Fintype ι]
    (v : ι → RatFunc L) (f : Polynomial L) :
    ∃ E : IntermediateField k L, Finite E ∧
      (∃ g : Polynomial E, g.map E.val.toRingHom = f) ∧
      ∃ w : ι → RatFunc E, ∀ i, liftConstants E.val.toRingHom (w i) = v i := by
  classical
  let coeffs : Finset L := f.coeffs ∪ Finset.univ.biUnion
    (fun i => (v i).num.coeffs ∪ (v i).denom.coeffs)
  let E := IntermediateField.adjoin k (coeffs : Set L)
  have memE (a : L) (ha : a ∈ coeffs) : a ∈ E :=
    IntermediateField.subset_adjoin k (coeffs : Set L) ha
  let : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun a _ => (Algebra.IsAlgebraic.isAlgebraic (R := k) a).isIntegral)
  have hE : Finite E := Finite.of_equiv _ (Module.finBasis k E).equivFun.symm.toEquiv
  refine ⟨E, hE, polynomial_lift k E f (fun a ha => memE a (Finset.mem_union_left _ ha)), ?_⟩
  have hcoe (i : ι) {a : L} (ha : a ∈ (v i).num.coeffs ∪ (v i).denom.coeffs) : a ∈ E :=
    memE a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩))
  have oneLift (i : ι) : ∃ y : RatFunc E, liftConstants E.val.toRingHom y = v i := by
    obtain ⟨n, hn⟩ := polynomial_lift k E (v i).num (fun _ h => hcoe i (Finset.mem_union_left _ h))
    obtain ⟨d, hd⟩ := polynomial_lift k E (v i).denom (fun _ h => hcoe i (Finset.mem_union_right _ h))
    refine ⟨algebraMap (Polynomial E) (RatFunc E) n / algebraMap (Polynomial E) (RatFunc E) d, ?_⟩
    rw [map_div₀, liftConstants_poly, liftConstants_poly, hn, hd, RatFunc.num_div_denom]
  exact ⟨fun i => (oneLift i).choose, fun i => (oneLift i).choose_spec⟩

end
end Fpt
