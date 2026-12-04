import Fpt.Section03.General.AffineImage
import Mathlib.Logic.Equiv.Option

/-! A nontrivial normal subgroup of the affine image of a transitive
three-point root action contains all four translations. This proves the
finite group obstruction needed at a totally ramified cubic place. -/
namespace Fpt.JointImage
noncomputable section
open SemidirectProduct Multiplicative
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]

def trans (v : V) : AffineGroup Γ V := inl (ofAdd v)

private theorem commute_trans (s : AffineGroup Γ V) (a : V) :
    s * trans a = trans (s.right • a) * s := by
  apply SemidirectProduct.ext
  · change s.left * ofAdd (s.right • a) = ofAdd (s.right • a) * ofAdd ((1:Γ) • s.left.toAdd)
    rw [one_smul,ofAdd_toAdd,mul_comm]
  · simp [trans]

/-- A nontrivial normal subgroup of the affine group contains all
translations whenever the linear action is faithful and transitive on
the nonzero vectors. -/
theorem translations_in_normal
    (faith : ∀ g : Γ, (∀ a : V, g • a=a) → g=1)
    (orbit : ∀ a b : V, a≠0 → b≠0 → ∃ g : Γ, g • a=b)
    (N : Subgroup (AffineGroup Γ V)) [N.Normal] (hn : N≠⊥) :
    ∀ v : V, trans (Γ := Γ) v ∈ N := by
  have nz : ∃ v : V, v≠0 ∧ trans (Γ := Γ) v∈N := by
    obtain ⟨⟨s,hs⟩,hsn⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
    have sn : s≠1 := fun e => hsn (Subtype.ext e)
    by_cases hr : s.right=1
    · have he : trans s.left.toAdd=s := SemidirectProduct.ext (ofAdd_toAdd _) (by simpa [trans] using hr.symm)
      refine ⟨s.left.toAdd,(fun h => sn ?_),he ▸ hs⟩
      rw [←he,h]
      exact inl.map_one
    · have moved : ∃ a : V, s.right • a≠a := by
        by_contra! h
        exact hr (faith _ h)
      obtain ⟨a,ha⟩ := moved
      have comm : s * trans a * s⁻¹ * (trans a)⁻¹ ∈ N := by
        have he : s * trans a * s⁻¹ * (trans a)⁻¹ = s * (trans a * s⁻¹ * (trans a)⁻¹) := by group
        rw [he]
        exact N.mul_mem hs (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hs) _)
      have he : s * trans a * s⁻¹ * (trans a)⁻¹ = trans (s.right • a - a) := by
        rw [commute_trans,mul_inv_cancel_right]
        simp only [trans,ofAdd_sub,div_eq_mul_inv,map_mul,map_inv]
      exact ⟨_,sub_ne_zero.mpr ha,he ▸ comm⟩
  obtain ⟨a,az,ha⟩ := nz
  intro b
  by_cases bz : b=0
  · subst b
    exact N.one_mem
  obtain ⟨g,rfl⟩ := orbit a b az bz
  have he : trans (Γ := Γ) (g • a) = inr g * trans a * (inr g)⁻¹ := by
    rw [commute_trans,mul_inv_cancel_right]
    rfl
  rw [he]
  exact Subgroup.Normal.conj_mem inferInstance _ ha _

theorem card_four_of_three (labels : {v : V // v≠0} ≃ Fin 3) : Nat.card V=4 := by
  classical
  let e := (Equiv.optionCongr labels.symm).trans (Equiv.optionSubtypeNe (0:V))
  exact (Nat.card_congr e).symm.trans (by simp)

theorem odd_normal_trivial [Finite Γ]
    (labels : {v : V // v≠0} ≃ Fin 3)
    (faith : ∀ g : Γ, (∀ a : V, g • a=a) → g=1)
    (orbit : ∀ a b : V, a≠0 → b≠0 → ∃ g : Γ, g • a=b)
    (N : Subgroup (AffineGroup Γ V)) (hn : N.Normal) (ho : Odd (Nat.card N)) : N=⊥ := by
  by_contra nontriv
  let j : Multiplicative V →* N := inl.codRestrict N (fun a =>
    (ofAdd_toAdd a) ▸ translations_in_normal faith orbit N nontriv a.toAdd)
  have inj : Function.Injective j := fun _ _ e => inl_injective (congrArg Subtype.val e)
  have hd := Subgroup.card_dvd_of_injective j inj
  have card : Nat.card (Multiplicative V)=4 := (Nat.card_congr Multiplicative.toAdd).trans (card_four_of_three labels)
  rw [card] at hd
  rcases hd with ⟨m,hm⟩
  rcases ho with ⟨n,hn'⟩
  omega

theorem cyclic_normal_trivial
    (labels : {v : V // v≠0} ≃ Fin 3) (two : ∀ a : V, (2:ℕ) • a=0)
    (faith : ∀ g : Γ, (∀ a : V, g • a=a) → g=1)
    (orbit : ∀ a b : V, a≠0 → b≠0 → ∃ g : Γ, g • a=b)
    (N : Subgroup (AffineGroup Γ V)) (hn : N.Normal) (hc : IsCyclic N) : N=⊥ := by
  by_contra nontriv
  let j : Multiplicative V →* N := inl.codRestrict N (fun a =>
    (ofAdd_toAdd a) ▸ translations_in_normal faith orbit N nontriv a.toAdd)
  have inj : Function.Injective j := fun _ _ e => inl_injective (congrArg Subtype.val e)
  let := isCyclic_of_injective j inj
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Multiplicative V)
  have hp : g^2=1 := Multiplicative.toAdd.injective (two g.toAdd)
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [orderOf_eq_card_of_forall_mem_zpowers hg] at hd
  have card : Nat.card (Multiplicative V)=4 := (Nat.card_congr Multiplicative.toAdd).trans (card_four_of_three labels)
  simp [card] at hd

/-- A nontrivial linear action makes the affine group nonabelian since
its commutator with a moving translation is nontrivial. -/
theorem affine_not_commutative (g : Γ) (v : V) (h : g • v≠v) :
    ¬∀ a b : AffineGroup Γ V, a*b=b*a := by
  intro ab
  have he := (commute_trans (inr g : AffineGroup Γ V) v).symm.trans (ab (inr g) (trans v))
  have same := mul_right_cancel he
  apply h
  exact ofAdd.injective (inl_injective same)

end
end Fpt.JointImage
