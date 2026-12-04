import Fpt.Section03.CharThree.WildCubic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-! Monic representatives of finite places and the finite set of
exceptional places in the common quadratic twist construction. -/
namespace Fpt.CompletedPlace
noncomputable section
open Polynomial UniqueFactorizationMonoid
attribute [local instance] Classical.decEq
variable {k : Type} [Field k]

/-- Every finite place of k(T) has a monic irreducible polynomial generator. -/
theorem monic_prime_representative (ν : FinitePlace k) :
    ∃ P : k[X], ∃ hP : Irreducible P, P.Monic ∧ CharThree.primePlace hP=ν := by
  let g := Submodule.IsPrincipal.generator ν.asIdeal
  have hg : Prime g := Submodule.IsPrincipal.prime_generator_of_isPrime ν.asIdeal ν.ne_bot
  let P := normalize g
  have hP : Irreducible P := (normalize_associated g).irreducible_iff.mpr hg.irreducible
  refine ⟨P,hP,monic_normalize hg.ne_zero,?_⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  change Ideal.span {normalize g}=ν.asIdeal
  rw [Ideal.span_singleton_eq_span_singleton.mpr (normalize_associated g),Ideal.span_singleton_generator]

/-- A finite list of all monic irreducibles dividing a nonzero polynomial. -/
def badPrimes (f : k[X]) : Finset k[X] := (normalizedFactors f).toFinset

theorem mem_badPrimes {f P : k[X]} (hf : f≠0) :
    P∈badPrimes f ↔ Irreducible P ∧ P.Monic ∧ P∣f := by
  rw [badPrimes,Multiset.mem_toFinset]
  exact Polynomial.mem_normalizedFactors_iff hf

/-- Away from this finite list all polynomial factors of f are units. -/
theorem not_dvd_of_not_bad {f P : k[X]} (hf : f≠0) (hP : Irreducible P) (hm : P.Monic)
    (outside : P∉badPrimes f) : ¬P∣f := fun hd => outside ((mem_badPrimes hf).mpr ⟨hP,hm,hd⟩)

end
end Fpt.CompletedPlace
