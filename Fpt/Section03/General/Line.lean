import Fpt.Section03.General.MordellWeilRank
import Fpt.Section03.General.SelmerExact

/-! Section 3.1. Consequences of a one-dimensional two-Selmer group for
an elliptic curve with an alternating Cassels–Tate pairing. -/
namespace Fpt.Selmer
noncomputable section
open Fpt.Kummer

/-- The exact-sequence deduction for the marked covering. Its class lifts
to an actual global point modulo doubling once the finite two-primary
group is equipped with its nondegenerate alternating pairing. -/
theorem line {M T S D : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup S] [AddCommGroup D]
    [Module.Finite ℤ M] [Finite S] (δ : modTwo M →+ T) (obs : T →+ torsionTwo S)
    (inj : Function.Injective δ) (exactness : δ.range=obs.ker) (surj : Function.Surjective obs)
    (size : Nat.card T=2) (primary : ∀ x : S, ∃ n : ℕ, (2^n : ℕ) • x=0)
    (B : S →+ S →+ D) (alt : ∀ x, B x x=0) (nd : ∀ x, (∀ y, B x y=0) → x=0)
    (noTwo : ∀ x : M, (2:ℕ) • x=0 → x=0) :
    Subsingleton S ∧ Function.Bijective δ ∧ Module.finrank ℤ M=1 ∧ Infinite M := by
  have tr := line_obstruction obs surj size primary B alt nd
  have onto : Function.Surjective δ := by
    intro t
    apply (show t ∈ δ.range → ∃ a, δ a=t from id)
    rw [exactness]
    exact Subsingleton.elim _ _
  have hm : Nat.card (modTwo M)=2 := (Nat.card_congr (Equiv.ofBijective δ ⟨inj,onto⟩)).trans size
  refine ⟨tr,⟨inj,onto⟩,rank_one_of_modTwo noTwo hm,?_⟩
  by_contra! hfin
  have := hfin
  have one : Subsingleton (torsionTwo M) := ⟨fun x y =>
    Subtype.ext ((noTwo x.val x.property).trans (noTwo y.val y.property).symm)⟩
  have bad : Nat.card (modTwo M)=1 := (card_modTwo M).trans (Nat.card_unique (α := torsionTwo M))
  omega

end
end Fpt.Selmer
