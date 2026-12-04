import Fpt.References.BrauerReciprocity.TameFactorization
import Mathlib.RingTheory.AdjoinRoot
import Fpt.Section03.General.FiniteBadPlaces
import Fpt.Section03.General.LocalResidue

/-! The monic polynomial indexing a closed point gives the uniformizer
of its completion and identifies the residue of every integral
polynomial with its image in the field k[T]/p. -/

namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Polynomial IsLocalRing
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k]

def primePlace (p : ClosedPoint k) : FinitePlace k := CharThree.primePlace p.property.1

theorem primePlace_bijective : Function.Bijective (primePlace (k:=k)) := by
  constructor
  · intro p q eq
    have span := congrArg (fun w : FinitePlace k => w.asIdeal) eq
    have assoc := Ideal.span_singleton_eq_span_singleton.mp span
    exact Subtype.ext (p.property.2.normalize_eq_self.symm.trans
      ((normalize_eq_normalize_iff.mpr ⟨assoc.dvd,assoc.symm.dvd⟩).trans q.property.2.normalize_eq_self))
  · intro w
    obtain ⟨p,hp,hm,hw⟩ := monic_prime_representative w
    exact ⟨⟨p,hp,hm⟩,hw⟩

def tamePlaceEquiv : Option (ClosedPoint k) ≃ Place k :=
  (Equiv.ofBijective primePlace primePlace_bijective).optionCongr

def primeResidueEquiv (p : ClosedPoint k) :
    AdjoinRoot p.val ≃+* ResidueField (integers (FieldAt (some (primePlace p) : Place k))) :=
  residueEquiv (primePlace p)

theorem primeResidueEquiv_mk (p : ClosedPoint k) (f : k[X]) :
    primeResidueEquiv p (AdjoinRoot.mk p.val f) =
      residue _ (integralMap (primePlace p) f) := rfl

def finiteUniformizer (p : ClosedPoint k) : (FieldAt (some (primePlace p) : Place k))ˣ :=
  Units.map (inclusion (some (primePlace p))).toMonoidHom (primeUnit p)

theorem finiteUniformizer_value (p : ClosedPoint k) :
    Valued.v (finiteUniformizer p : FieldAt (some (primePlace p)))=WithZero.exp (-1:ℤ) := by
  change Valued.v (inclusion (some (primePlace p)) (algebraMap k[X] (RatFunc k) p.val))=_
  rw [value_inclusion]
  change (primePlace p).valuation (RatFunc k) (algebraMap k[X] (RatFunc k) p.val)=_
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact (primePlace p).intValuation_singleton p.property.1.ne_zero rfl

def polynomialIntegralUnit (p : ClosedPoint k) (f : k[X]) (h : ¬p.val ∣ f) :
    (integers (FieldAt (some (primePlace p) : Place k)))ˣ :=
  ((residue_ne_zero_iff_isUnit _).mp (fun eq => h ((AdjoinRoot.mk_eq_zero.mp
    ((primeResidueEquiv p).injective ((primeResidueEquiv_mk p f).trans (eq.trans (map_zero _).symm))))))).unit

theorem polynomialIntegralUnit_val (p : ClosedPoint k) (f : k[X]) (h : ¬p.val ∣ f) :
    (polynomialIntegralUnit p f h : integers (FieldAt (some (primePlace p)))) = integralMap (primePlace p) f :=
  IsUnit.unit_spec _

theorem polynomialIntegralUnit_residue (p : ClosedPoint k) (f : k[X]) (h : ¬p.val ∣ f) :
    (Units.map (residue _).toMonoidHom (polynomialIntegralUnit p f h) : ResidueField (integers (FieldAt (some (primePlace p))))) =
      primeResidueEquiv p (AdjoinRoot.mk p.val f) := by
  change residue _ (polynomialIntegralUnit p f h : integers (FieldAt (some (primePlace p))))=_
  rw [polynomialIntegralUnit_val,primeResidueEquiv_mk]

end
end Fpt.BrauerReciprocity
