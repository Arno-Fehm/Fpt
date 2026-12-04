import Fpt.Section03.CharThree.NativeSurgery

/-! Application of one-prime surgery to the two specific quartics of §3.3.
The selected twisting primes must preserve admissibility and have the
listed local effects on the two actual Kummer images. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace
attribute [local instance] Classical.decEq
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k
local notation "ι" => algebraMap k[X] (RatFunc k)

def pairCoefficient (m w₁ w₂ : k[X]) (i : Bool) : F :=
  if i then ι (A (lambda (G m) w₂)) else ι (A (lambda (G m) w₁))

abbrev pairParameter (m d : k[X]) (i : Bool) := pairTwist (ι m) (ι d) i

/-- Local data on a single new twisting factor in the common-twist
argument. The final index distinguishes the active and companion curves. -/
structure PrimeChange {A : Bool → F} {t s : Bool → F} (h : ∀ i, MarkedSelmerClass (A i) (t i))
    (i : Bool) (b : twistGlobalH (A i) (t i)) (v : Place k) : Prop where
  smoothTwist : ∀ j, s j≠0
  away : ∀ j P, P≠v →
    pulledKummer (h j).smooth (h j).twist_ne_zero (smoothTwist j) P=twistKummer (A j) (t j) P
  transverse : Disjoint (twistKummer (A i) (t i) v)
    (pulledKummer (h i).smooth (h i).twist_ne_zero (smoothTwist i) v)
  line : Nat.card (twistKummer (A i) (t i) v)=2
  markedZero : twistLoc (A i) (t i) v (absoluteBranchClass (h i).smooth (h i).twist_ne_zero)=0
  otherNonzero : twistLoc (A i) (t i) v b≠0
  inactive : Subsingleton (twistLocalH (A (!i)) (t (!i)) v)

theorem PrimeChange.effect [Finite k] {A t s : Bool → F} (h : ∀ i, MarkedSelmerClass (A i) (t i))
    (i : Bool) (b : selmerGroup ((t i)^2*A i) ((t i)^3*A i)
      (mul_ne_zero (pow_ne_zero _ (h i).twist_ne_zero) (h i).smooth))
    {v : Place k} (p : PrimeChange (s:=s) h i b.val v) :
    ∃ h' : ∀ j, MarkedSelmerClass (A j) (s j),
      (h' i).order<(h i).order ∧ (h' (!i)).order=(h (!i)).order := by
  obtain ⟨active,dec⟩ := active_twist (h i) (p.smoothTwist i) b v (p.away i) p.transverse
    p.line p.markedZero p.otherNonzero
  have same (w : Place k) : pulledKummer (h (!i)).smooth (h (!i)).twist_ne_zero (p.smoothTwist (!i)) w=
      twistKummer (A (!i)) (t (!i)) w := by
    by_cases hw : w=v
    · subst w
      have := p.inactive
      exact Subsingleton.elim _ _
    · exact p.away _ _ hw
  obtain ⟨inactive,eq⟩ := inactive_twist (h (!i)) (p.smoothTwist (!i)) same
  have h' (j : Bool) : MarkedSelmerClass (A j) (s j) := by
    cases i <;> cases j <;> first | exact active | exact inactive
  exact ⟨h',dec,eq⟩

/-- Only the local prime choice remains after forming the two actual
initial Selmer classes, comparing new and old Selmer groups and iterating. -/
def PairPrimeSelection (k : Type) [Field k] [CharP k 3] : Prop :=
  ∀ (m w₁ w₂ : k[X]), QuarticPair m w₁ w₂ →
    let A := pairCoefficient m w₁ w₂
    ∃ good : k[X] → Prop, good 1 ∧ ∀ (d : k[X]), good d →
      ∀ (h : ∀ j, MarkedSelmerClass (A j) (pairParameter m d j)) (i : Bool),
      ∀ b : selmerGroup ((pairParameter m d i)^2*A i) ((pairParameter m d i)^3*A i)
        (mul_ne_zero (pow_ne_zero _ (h i).twist_ne_zero) (h i).smooth),
      b≠0 → b≠(h i).generator →
      ∃ p : k[X], good (p*d) ∧ ∃ v : Place k,
        PrimeChange (s:=pairParameter m (p*d)) h i b.val v

theorem commonSelmerLines_of_primeSelection [Finite k] (primes : PairPrimeSelection k) : CommonSelmerLines k := by
  intro m w₁ w₂ pair
  obtain ⟨good,base,step⟩ := primes _ _ _ pair
  obtain ⟨initial₁,initial₂⟩ := pair.initialSelmerClasses
  let A := pairCoefficient m w₁ w₂
  have initial (i : Bool) : MarkedSelmerClass (A i) (pairTwist (ι m) 1 i) := by
    cases i
    · exact initial₁
    · simpa [A,pairCoefficient,pairTwist] using initial₂
  obtain ⟨d,_,lines⟩ := simultaneous_descent A (ι m) good base initial (by
    intro d hd
    dsimp only
    intro h i b hb hi
    obtain ⟨p,hp,v,hv⟩ := step d hd h i b hb hi
    exact ⟨p,hp,hv.effect h i b⟩)
  exact ⟨ι d,lines false,lines true⟩

theorem isPolePredicate_of_primeSelection (primes : PairPrimeSelection (ZMod 3)) :
    Fpt.IsPolePredicate 3 2 formula :=
  isPolePredicate_of_commonSelmerLines (commonSelmerLines_of_primeSelection primes)

end
end Fpt.CharThree
