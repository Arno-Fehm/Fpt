import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! A finite exceptional set of primes of the base gives a finite
exceptional set of primes of its integral closure. -/
namespace Fpt.MilneSelmer
open IsDedekindDomain
variable {A R : Type*} [CommRing A] [IsDedekindDomain A] [CommRing R]
  [IsDedekindDomain R] [Algebra A R] [Algebra.IsIntegral A R] [FaithfulSMul A R]

theorem finite_primes_above (B : Set (HeightOneSpectrum A)) (h : B.Finite) :
    (HeightOneSpectrum.under A (B:=R) ⁻¹' B).Finite := by
  have fiber (p : HeightOneSpectrum A) : {q : HeightOneSpectrum R | q.under A = p}.Finite := by
    have inj : Function.Injective (HeightOneSpectrum.asIdeal (R:=R)) := fun _ _ he => HeightOneSpectrum.ext he
    refine ((IsDedekindDomain.primesOver_finite p.asIdeal R).preimage inj.injOn).subset ?_
    intro q hq
    exact ⟨inferInstance,⟨(congrArg HeightOneSpectrum.asIdeal hq).symm⟩⟩
  exact (h.biUnion (fun p _ => fiber p)).subset (fun q hq =>
    Set.mem_iUnion₂.mpr ⟨q.under A,hq,rfl⟩)

end Fpt.MilneSelmer
