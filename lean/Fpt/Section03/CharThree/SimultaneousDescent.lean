import Fpt.Section03.CharThree.LiteratureDescent
import Fpt.Section03.General.TransportedSurgery

/-! The finite descent with the original two marked classes. A step selects
a new monic twisting polynomial at a good prime, outside the distinguished
places. Admissibility can thus record all conditions needed at the next step. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3]
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1200000

/-- Order of the actual Selmer group containing the marked branch class. -/
def MarkedSelmerClass.order {A t : RatFunc k} (h : MarkedSelmerClass A t) : ℕ :=
  Nat.card (selmerGroup (t^2*A) (t^3*A) (mul_ne_zero (pow_ne_zero _ h.twist_ne_zero) h.smooth))

theorem MarkedSelmerClass.line_of_order {A t : RatFunc k} (h : MarkedSelmerClass A t) (ho : h.order=2) :
    MarkedSelmerLine A t := ⟨h.smooth,h.twist_ne_zero,ho,h.marked⟩

/-- A marked group of order different from two contains a class independent
of the marked one. Over 𝔽₂ it suffices to exclude zero and the generator. -/
theorem MarkedSelmerClass.exists_independent {A t : RatFunc k} (h : MarkedSelmerClass A t)
    (ho : h.order≠2) :
    ∃ b : selmerGroup (t^2*A) (t^3*A) (mul_ne_zero (pow_ne_zero _ h.twist_ne_zero) h.smooth),
      b≠0 ∧ b≠h.generator := by
  by_contra! hn
  apply ho
  apply (Nat.card_eq_two_iff' 0).mpr
  exact ⟨h.generator,h.generator_ne_zero,hn⟩

/-- The actual initial twisting parameters are 1 and the second
quartic's multiplier. A new d multiplies both simultaneously. -/
def pairTwist (m d : RatFunc k) (i : Bool) : RatFunc k := if i then d*m else d

/-- Iterate the one-prime comparison, always choosing the independent class
in the actual current Selmer group. The cardinality of the inactive
Selmer group is preserved, and the sum of the two orders decreases. -/
theorem simultaneous_descent (A : Bool → RatFunc k) (m : RatFunc k)
    (good : k[X] → Prop) (base : good 1)
    (start : ∀ i, MarkedSelmerClass (A i) (pairTwist m 1 i))
    (prime : ∀ (d : k[X]), good d →
      let δ := algebraMap k[X] (RatFunc k) d
      ∀ (h : ∀ i, MarkedSelmerClass (A i) (pairTwist m δ i)) (i : Bool),
      ∀ b : selmerGroup ((pairTwist m δ i)^2*A i) ((pairTwist m δ i)^3*A i)
        (mul_ne_zero (pow_ne_zero _ (h i).twist_ne_zero) (h i).smooth),
      b≠0 → b≠(h i).generator →
      ∃ p : k[X], good (p*d) ∧
        ∃ h' : ∀ j, MarkedSelmerClass (A j) (pairTwist m (algebraMap k[X] (RatFunc k) (p*d)) j),
          (h' i).order<(h i).order ∧ (h' (!i)).order=(h (!i)).order) :
    ∃ d : k[X], good d ∧ ∀ i, MarkedSelmerLine (A i) (pairTwist m (algebraMap k[X] (RatFunc k) d) i) := by
  let ι := algebraMap k[X] (RatFunc k)
  have go (n : ℕ) (d : k[X]) (hd : good d) (h : ∀ i, MarkedSelmerClass (A i) (pairTwist m (ι d) i))
      (hn : (h false).order+(h true).order=n) :
      ∃ D : k[X], good D ∧ ∀ i, MarkedSelmerLine (A i) (pairTwist m (ι D) i) := by
    induction n using Nat.strong_induction_on generalizing d with
    | h n ih =>
      by_cases finished : ∀ i, (h i).order=2
      · exact ⟨d,hd,fun i => (h i).line_of_order (finished i)⟩
      obtain ⟨i,hi⟩ := Classical.not_forall.mp finished
      obtain ⟨b,hb,hind⟩ := (h i).exists_independent hi
      obtain ⟨p,hp,h',dec,same⟩ := prime d hd h i b hb hind
      apply ih _ _ (p*d) hp h' rfl
      cases i
      · change (h' true).order=(h true).order at same
        omega
      · change (h' false).order=(h false).order at same
        omega
  have h₁ : ∀ i, MarkedSelmerClass (A i) (pairTwist m (ι 1) i) := by simpa only [map_one] using start
  exact go _ 1 base h₁ rfl

end
end Fpt.CharThree
