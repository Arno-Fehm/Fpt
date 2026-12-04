import Fpt.Section03.General.NormalSubgroupCohomology
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! The joint-image step in the common twist. The full S₃ action is
expressed intrinsically as the full permutation action on the three
nonzero geometric two-torsion points. -/
namespace Fpt.JointImage
noncomputable section
variable {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]

def FullAction (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] : Prop :=
  ∀ σ : Equiv.Perm {a : V // a ≠ 0}, ∃ g : G, ∀ a, g • a.val = (σ a).val

private theorem transitive (full : FullAction G V) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ g : G, g • a = b := by
  classical
  let x : {z : V // z ≠ 0} := ⟨a,ha⟩
  let y : {z : V // z ≠ 0} := ⟨b,hb⟩
  obtain ⟨g,hg⟩ := full (Equiv.swap x y)
  exact ⟨g,by simpa only [Equiv.swap_apply_left] using hg x⟩

private theorem movable (full : FullAction G V) (two : ∀ a : V, (2:ℕ) • a=0)
    {a b : V} (ha : a≠0) (hb : b≠0) (diff : a ≠ b) :
    ∃ g : G, g • a ≠ a ∧ g • b = b := by
  classical
  have hs : a+b ≠ 0 := by
    intro hz
    apply diff
    have hn : -b=b := (eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using two b)).symm
    exact (eq_neg_of_add_eq_zero_left hz).trans hn
  let x : {z : V // z ≠ 0} := ⟨a,ha⟩
  let y : {z : V // z ≠ 0} := ⟨b,hb⟩
  let z : {z : V // z ≠ 0} := ⟨a+b,hs⟩
  have xz : a+b ≠ a := by simpa using hb
  have yz : y ≠ z := fun h => ha (by simpa [y,z,eq_comm] using congrArg Subtype.val h)
  have yx : y ≠ x := fun h => diff (congrArg Subtype.val h.symm)
  obtain ⟨g,hg⟩ := full (Equiv.swap x z)
  refine ⟨g,?_,?_⟩
  · have he : g • a=a+b := by simpa only [Equiv.swap_apply_left] using hg x
    exact he ▸ xz
  · simpa only [Equiv.swap_apply_of_ne_of_ne yx yz] using hg y

/-- If none of the two projections and their sum vanishes on a stable
joint image, then the joint image is the whole V×V. This proves the
semisimplicity argument for the concrete two-torsion representation. -/
theorem full_of_independent (full : FullAction G V) (two : ∀ a : V, (2:ℕ) • a=0)
    (S : AddSubgroup (V × V)) (stable : ∀ g : G, ∀ z ∈ S, (g • z.1,g • z.2) ∈ S)
    (first : ∃ z ∈ S, z.1≠0) (second : ∃ z ∈ S, z.2≠0) (different : ∃ z ∈ S, z.1≠z.2) :
    S = ⊤ := by
  obtain ⟨x,hx,h₁⟩ := first
  obtain ⟨y,hy,h₂⟩ := second
  have left (a : V) (ha : a≠0) (h : (a,0) ∈ S) : S=⊤ := by
    have allAxis (z : V) : (z,0) ∈ S := by
      by_cases hz : z=0
      · subst z; exact S.zero_mem
      obtain ⟨g,hg⟩ := transitive full ha hz
      simpa only [hg,smul_zero] using stable g (a,0) h
    apply top_unique
    rintro ⟨b,c⟩ _
    by_cases hc : c=0
    · exact hc ▸ allAxis b
    obtain ⟨g,hg⟩ := transitive full h₂ hc
    have pair := stable g y hy
    rw [hg] at pair
    have eq : (b-(g • y.1),0)+(g • y.1,c) = (b,c) := by ext <;> simp
    exact eq ▸ S.add_mem (allAxis _) pair
  have right (b : V) (hb : b≠0) (h : (0,b) ∈ S) : S=⊤ := by
    have allAxis (z : V) : (0,z) ∈ S := by
      by_cases hz : z=0
      · subst z; exact S.zero_mem
      obtain ⟨g,hg⟩ := transitive full hb hz
      simpa only [hg,smul_zero] using stable g (0,b) h
    apply top_unique
    rintro ⟨a,c⟩ _
    by_cases ha : a=0
    · exact ha ▸ allAxis c
    obtain ⟨g,hg⟩ := transitive full h₁ ha
    have pair := stable g x hx
    rw [hg] at pair
    have eq : (0,c-(g • x.2))+(a,g • x.2) = (a,c) := by ext <;> simp
    exact eq ▸ S.add_mem (allAxis _) pair
  obtain ⟨⟨a,b⟩,hab,hne⟩ := different
  change a≠b at hne
  by_cases ha : a=0
  · subst a; exact right b (Ne.symm hne) hab
  by_cases hb : b=0
  · subst b; exact left a hne hab
  obtain ⟨g,hg,hb'⟩ := movable full two ha hb hne
  have h := S.sub_mem (stable g (a,b) hab) hab
  change (g • a-a,g • b-b) ∈ S at h
  rw [hb',sub_self] at h
  exact left _ (sub_ne_zero.mpr hg) h

end
end Fpt.JointImage
