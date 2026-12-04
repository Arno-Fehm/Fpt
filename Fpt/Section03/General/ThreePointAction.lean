import Fpt.Section03.General.CocycleExtension
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! The full action on the three nonzero two-torsion points supplies both
the cohomological vanishing and the two Frobenius types used by prime
selection. The identification is independent of a Weierstrass model. -/
namespace Fpt.JointImage
noncomputable section
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]

/-- A faithful full permutation action on the three nonzero points. -/
structure ThreePointAction (Γ V : Type*) [Group Γ] [AddCommGroup V] [DistribMulAction Γ V] where
  labels : {a : V // a ≠ 0} ≃ Fin 3
  galois : Γ ≃* Equiv.Perm (Fin 3)
  compatible : ∀ g (a : {x : V // x≠0}), g • a.val = (labels.symm ((galois g) (labels a))).val

namespace ThreePointAction
variable (E : ThreePointAction Γ V)

include E in
theorem full : FullAction Γ V := by
  intro σ
  let g := E.galois.symm (E.labels.permCongr σ)
  refine ⟨g,fun a => ?_⟩
  simp [E.compatible g a,g]

private def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private theorem cycle_even : cycle ∈ alternatingGroup (Fin 3) :=
  Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide)) (Equiv.Perm.swap_isSwap_iff.mpr (by decide))

private theorem cycle_moves (i : Fin 3) : cycle i≠i := by
  fin_cases i <;> decide

private theorem zero_if_fixed_by_cycle (a : V) (fixed : E.galois.symm cycle • a=a) : a=0 := by
  by_contra nonzero
  let z : {x : V // x≠0} := ⟨a,nonzero⟩
  have h := E.compatible (E.galois.symm cycle) z
  rw [E.galois.apply_symm_apply] at h
  have he : (E.labels.symm (cycle (E.labels z))).val = z.val := h.symm.trans fixed
  exact cycle_moves (E.labels z) (by simpa using congrArg E.labels (Subtype.ext he))

/-- All one-cocycles on the S₃ two-torsion field are coboundaries. -/
theorem hOne (E : ThreePointAction Γ V) (two : ∀ x : V, (2:ℕ) • x=0) :
    ∀ c : Γ → V, (∀ g h, c (g*h)=c g+g • c h) → ∃ a : V, ∀ g, c g=g • a-a := by
  let A := alternatingGroup (Fin 3)
  let H := A.comap E.galois.toMonoidHom
  let e : H ≃ A := E.galois.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  have : Finite H := Finite.of_equiv A e.symm
  have card : Nat.card H=3 := (Nat.card_congr e).trans (by rw [nat_card_alternatingGroup,Nat.card_fin]; decide)
  have hcy : E.galois.symm cycle ∈ H := by
    change E.galois (E.galois.symm cycle) ∈ A
    rw [E.galois.apply_symm_apply]
    exact cycle_even
  exact Fpt.Kummer.coboundary_of_odd_normal H (by rw [card]; decide) two
    (fun a ha => E.zero_if_fixed_by_cycle a (ha ⟨_,hcy⟩))

/-- A three-cycle has no invariant point and its difference map is
surjective, so its unramified coinvariant group is zero. -/
theorem exists_cycle (E : ThreePointAction Γ V) [Finite V] :
    ∃ g : Γ, (∀ x : V, g • x=x → x=0) ∧ Function.Surjective (fun x : V => g • x-x) := by
  let g := E.galois.symm cycle
  refine ⟨g,E.zero_if_fixed_by_cycle,Finite.injective_iff_surjective.mp ?_⟩
  intro x y he
  apply sub_eq_zero.mp
  apply E.zero_if_fixed_by_cycle
  rw [smul_sub]
  change g • x-g • y=x-y
  change g • x-x=g • y-y at he
  calc
    g • x - g • y = (g • x - x) - (g • y - y) + (x-y) := by abel
    _ = x-y := by rw [he,sub_self,zero_add]

/-- The unramified coinvariant space is the quotient by this endomorphism. -/
def difference (g : Γ) : V →+ V where
  toFun x := g • x-x
  map_zero' := by simp
  map_add' x y := by simp only [smul_add]; abel

private def transposition : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem transposition_fixed (j : Fin 3) : transposition j = j ↔ j = 2 := by
  fin_cases j <;> decide

/-- The chosen transposition has two fixed points and a two-element
unramified coinvariant group. -/
theorem exists_transposition (E : ThreePointAction Γ V) [Finite V] :
    ∃ g : Γ, Nat.card (difference (V := V) g).ker = 2 ∧
      Nat.card (V ⧸ (difference (V := V) g).range) = 2 := by
  let g := E.galois.symm transposition
  let t := E.labels.symm 2
  have fixed (z : {x : V // x ≠ 0}) : g • z.val = z.val ↔ z=t := by
    rw [E.compatible g z]
    change (E.labels.symm ((E.galois (E.galois.symm transposition)) (E.labels z))).val = z.val ↔ _
    rw [E.galois.apply_symm_apply,←Subtype.ext_iff]
    constructor
    · intro h
      have h' := congrArg E.labels h
      have j := (transposition_fixed (E.labels z)).mp (by simpa using h')
      exact E.labels.injective (by simpa [t] using j)
    · rintro rfl
      change E.labels.symm (transposition (E.labels (E.labels.symm 2))) = E.labels.symm 2
      rw [E.labels.apply_symm_apply,(transposition_fixed 2).mpr rfl]
  let d := difference (V := V) g
  have mem (x : V) : x ∈ d.ker ↔ g • x=x := sub_eq_zero
  let w : d.ker := ⟨t.val,(mem _).mpr ((fixed t).mpr rfl)⟩
  have card : Nat.card d.ker=2 := by
    apply (Nat.card_eq_two_iff' (0 : d.ker)).mpr
    refine ⟨w,(fun he => t.property (congrArg Subtype.val he)),?_⟩
    intro y hy
    have yn : y.val≠0 := fun h => hy (Subtype.ext h)
    have he := (fixed ⟨y.val,yn⟩).mp ((mem y.val).mp y.property)
    exact Subtype.ext (show y.val=t.val from congrArg (fun z : {x : V // x≠0} => z.val) he)
  refine ⟨g,card,?_⟩
  change Nat.card (V ⧸ d.range)=2
  rw [←card]
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := d.range)) ?_
  rw [←AddSubgroup.index_eq_card,AddSubgroup.index_mul_card,AddSubgroup.card_ker_mul_card_range]

/-- Frobenius specifications on the first curve: choose a transposition
and a lift on which the two independent Selmer cocycles represent zero
and the unique nonzero coinvariant, respectively. -/
theorem prescribed_transposition (E : ThreePointAction Γ V) [Finite V] {G : Type*} [Group G]
    (ρ : G →* Γ) (surj : Function.Surjective ρ)
    (two : ∀ x : V, (2:ℕ) • x=0) (a b : G → V)
    (ha : Crossed ρ a) (hb : Crossed ρ b) (an : ¬Principal ρ a) (bn : ¬Principal ρ b)
    (ab : ¬Principal ρ (fun g => a g-b g)) :
    ∃ g : G, a g=0 ∧ b g∉(difference (V := V) (ρ g)).range ∧
      Nat.card (V ⧸ (difference (V := V) (ρ g)).range)=2 := by
  obtain ⟨σ,_,card⟩ := E.exists_transposition
  let R := (difference (V := V) σ).range
  have miss : ∃ y : V, y∉R := by
    by_contra! h
    have eq : R=⊤ := top_unique (fun x _ => h x)
    change Nat.card (V ⧸ R)=2 at card
    rw [←AddSubgroup.index_eq_card,eq,AddSubgroup.index_top] at card
    contradiction
  obtain ⟨y,hy⟩ := miss
  obtain ⟨g,hg,ag,bg⟩ := lift_coordinates ρ surj a b ha hb
    (independent_kernel_surj ρ surj E.full two (E.hOne two) a b ha hb an bn ab) σ 0 y
  exact ⟨g,ag,by simpa only [hg,bg] using hy,by simpa only [hg] using card⟩

end ThreePointAction
end
end Fpt.JointImage
