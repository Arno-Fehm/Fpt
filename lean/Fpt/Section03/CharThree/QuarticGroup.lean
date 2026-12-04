import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-! A transitive quartic group with a cubic orbit and a nontrivial
quadratic quotient is the full symmetric group. -/
namespace Fpt.CharThree
noncomputable section

private theorem alternating_no_index_two (X : Type) [Fintype X] [DecidableEq X]
    (H : Subgroup (alternatingGroup X)) : H.index≠2 := by
  intro h
  let := H.normal_of_index_eq_two h
  have ht : H=⊤ := by
    apply top_unique
    rw [← alternatingGroup.closure_isThreeCycles_eq_top,Subgroup.closure_le]
    intro g hg
    have htwo := H.pow_index_mem g
    rw [h] at htwo
    have hthree : g^3=1 := by
      apply Subtype.ext
      change (g : Equiv.Perm X)^3=1
      rw [← (show (g : Equiv.Perm X).IsThreeCycle from hg).orderOf,pow_orderOf_eq_one]
    have hfour : (g^2)^2=g := by
      rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,hthree,one_mul]
    exact hfour ▸ H.pow_mem htwo 2
  rw [ht,Subgroup.index_top] at h
  contradiction

/-- The order and subgroup-index argument underlying the two sign fields:
a subgroup of S₄ of order divisible by 3 and 4 with an index-two subgroup is S₄. -/
theorem quartic_subgroup_eq_top {X : Type} [Fintype X] [DecidableEq X] (hX : Fintype.card X=4)
    (H : Subgroup (Equiv.Perm X)) (h3 : 3∣Nat.card H) (h4 : 4∣Nat.card H)
    (hquad : ∃ J : Subgroup H, J.index=2) : H=⊤ := by
  have htotal : H.index*Nat.card H=24 := by
    rw [H.index_mul_card,Nat.card_eq_fintype_card,Fintype.card_perm,hX]
    decide
  have h12 : 12∣Nat.card H := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3 h4
  obtain ⟨r,hr⟩ := h12
  have hindex : H.index∣2 := ⟨r,by rw [hr] at htotal; nlinarith⟩
  rcases (Nat.dvd_prime Nat.prime_two).1 hindex with h|h
  · exact H.index_eq_one.1 h
  · obtain rfl := Equiv.Perm.eq_alternatingGroup_of_index_eq_two h
    obtain ⟨J,hJ⟩ := hquad
    exact False.elim (alternating_no_index_two X J hJ)

end
end Fpt.CharThree
