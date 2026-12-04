import Fpt.Section03.General.ThreePointAction
import Fpt.Section03.General.GaloisDisjointness

/-! The local action on three nonzero two-torsion points can be either
cyclic of order three or S₃. Transitivity alone implies the H¹ vanishing
of the finite splitting field action. -/
namespace Fpt.JointImage
noncomputable section
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]

structure LocalThreeAction (Γ V : Type*) [Group Γ] [AddCommGroup V] [DistribMulAction Γ V] where
  labels : {v : V // v≠0} ≃ Fin 3
  linear : Γ →* SThree
  faithful : Function.Injective linear
  compatible : ∀ g (a : {v : V // v≠0}), g • a.val = (labels.symm ((linear g) (labels a))).val
  transitive : ∀ i j : Fin 3, ∃ g : Γ, (linear g) i=j

namespace LocalThreeAction
variable (E : LocalThreeAction Γ V)

theorem faithful_action (E : LocalThreeAction Γ V) (g : Γ) (h : ∀ x : V, g • x=x) : g=1 := by
  apply E.faithful
  apply Equiv.ext
  intro j
  have he := (E.compatible g (E.labels.symm j)).symm.trans (h _)
  simpa using congrArg E.labels (Subtype.ext he)

theorem supports_orbit (E : LocalThreeAction Γ V) (x y : V) (hx : x≠0) (hy : y≠0) : ∃ g : Γ, g • x=y := by
  let a : {v : V // v≠0} := ⟨x,hx⟩
  let b : {v : V // v≠0} := ⟨y,hy⟩
  obtain ⟨g,hg⟩ := E.transitive (E.labels a) (E.labels b)
  exact ⟨g,by simpa only [hg,E.labels.symm_apply_apply] using E.compatible g a⟩

private theorem even_element : ∃ g : Γ, E.linear g ∈ alternatingGroup (Fin 3) ∧ E.linear g≠1 := by
  obtain ⟨g,hg⟩ := E.transitive 0 1
  obtain ⟨h,hh⟩ := E.transitive 0 2
  have gn : E.linear g≠1 := fun he => (by simp [he] at hg : False)
  have hn : E.linear h≠1 := fun he => (by simp [he] at hh : False)
  by_cases eg : E.linear g ∈ alternatingGroup (Fin 3)
  · exact ⟨g,eg,gn⟩
  by_cases eh : E.linear h ∈ alternatingGroup (Fin 3)
  · exact ⟨h,eh,hn⟩
  have ng : Equiv.Perm.sign (E.linear g) = -1 := (Int.units_eq_one_or _).resolve_left eg
  have nh : Equiv.Perm.sign (E.linear h) = -1 := (Int.units_eq_one_or _).resolve_left eh
  refine ⟨g*h⁻¹,?_,?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup,map_mul,map_inv,map_mul,map_inv,ng,nh]
    decide
  · intro he
    have ge : E.linear g = E.linear h := by
      simpa only [map_mul,map_inv,mul_inv_eq_one] using he
    have e := hg.symm.trans ((DFunLike.congr_fun ge 0).trans hh)
    exact (by decide : (1:Fin 3)≠2) e

theorem hOne (E : LocalThreeAction Γ V) (two : ∀ x : V, (2:ℕ) • x=0) :
    ∀ c : Γ → V, (∀ g h, c (g*h)=c g+g • c h) → ∃ a : V, ∀ g, c g=g • a-a := by
  let H := (alternatingGroup (Fin 3)).comap E.linear
  let l : H →* alternatingGroup (Fin 3) := (E.linear.comp H.subtype).codRestrict _ (fun g => g.property)
  have inj : Function.Injective l := fun _ _ h => Subtype.ext (E.faithful (congrArg Subtype.val h))
  let : Finite H := Finite.of_injective l inj
  have hd := Subgroup.card_dvd_of_injective l inj
  rw [nat_card_alternatingGroup,Nat.card_fin] at hd
  change Nat.card H ∣ 3 at hd
  have odd : Odd (Nat.card H) := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h|h <;> rw [h] <;> decide
  obtain ⟨g,hg,gn⟩ := E.even_element
  apply Fpt.Kummer.coboundary_of_odd_normal H odd two
  intro a fixed
  by_contra nonzero
  let x : {v : V // v≠0} := ⟨a,nonzero⟩
  have he := (E.compatible g x).symm.trans (fixed ⟨g,hg⟩)
  apply even_moves hg gn (E.labels x)
  have vz : E.labels.symm ((E.linear g) (E.labels x)) = x := Subtype.ext he
  simpa using congrArg E.labels vz

end LocalThreeAction
end
end Fpt.JointImage
