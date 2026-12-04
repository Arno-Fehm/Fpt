import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-! The independent sign fields in the prime-selection argument. The
statements use restriction homomorphisms, so they also handle subextensions
inside a fixed separable closure. -/
namespace Fpt.JointImage
noncomputable section
open Equiv Equiv.Perm

abbrev SThree := Equiv.Perm (Fin 3)

private theorem list_three_permutations (g : SThree) :
    g=1 ∨ g=swap 0 1 ∨ g=swap 0 2 ∨ g=swap 1 2 ∨
    g=swap 0 1 * swap 1 2 ∨ g=swap 1 2 * swap 0 1 := by
  have n01 := g.injective.ne (by decide : (0:Fin 3)≠1)
  have n02 := g.injective.ne (by decide : (0:Fin 3)≠2)
  have n12 := g.injective.ne (by decide : (1:Fin 3)≠2)
  generalize h0 : g 0=x
  generalize h1 : g 1=y
  generalize h2 : g 2=z
  fin_cases x <;> fin_cases y <;> fin_cases z
  all_goals first | exact (n01 (h0.trans h1.symm)).elim | exact (n02 (h0.trans h2.symm)).elim |
    exact (n12 (h1.trans h2.symm)).elim | skip
  all_goals
    first | left; apply Equiv.ext; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2
          | right; left; apply Equiv.ext; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2
          | right; right; left; apply Equiv.ext; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2
          | right; right; right; left; apply Equiv.ext; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2
          | right; right; right; right; left; apply Equiv.ext; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2
          | right; right; right; right; right; apply Equiv.ext; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2

/-- Every nonidentity even permutation of the three roots is a three-cycle. -/
theorem even_moves {σ : SThree} (hσ : σ ∈ alternatingGroup (Fin 3)) (hne : σ≠1)
    (j : Fin 3) : σ j≠j := by
  rcases list_three_permutations σ with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  · simp [mem_alternatingGroup,sign_swap (by decide : (0:Fin 3)≠1)] at hσ
  · simp [mem_alternatingGroup,sign_swap (by decide : (0:Fin 3)≠2)] at hσ
  · simp [mem_alternatingGroup,sign_swap (by decide : (1:Fin 3)≠2)] at hσ
  · fin_cases j <;> decide
  · fin_cases j <;> decide

/-- A proper normal subgroup of S₃ is contained in its alternating
subgroup; every nontrivial Galois quotient therefore sees the sign. -/
theorem proper_normal_le_sign (H : Subgroup SThree) [H.Normal] (hp : H≠⊤) :
    H ≤ alternatingGroup (Fin 3) := by
  intro g hg
  by_contra h
  have isSwap : g.IsSwap := by
    rcases list_three_permutations g with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h (Subgroup.one_mem _)).elim
    · exact swap_isSwap_iff.mpr (by decide)
    · exact swap_isSwap_iff.mpr (by decide)
    · exact swap_isSwap_iff.mpr (by decide)
    · exact (h (mul_mem_alternatingGroup_of_isSwap (swap_isSwap_iff.mpr (by decide)) (swap_isSwap_iff.mpr (by decide)))).elim
    · exact (h (mul_mem_alternatingGroup_of_isSwap (swap_isSwap_iff.mpr (by decide)) (swap_isSwap_iff.mpr (by decide)))).elim
  obtain ⟨a,b,hab,eq⟩ := isSwap
  apply hp
  rw [eq_top_iff,←closure_isSwap,H.closure_le]
  rintro σ ⟨c,d,hcd,rfl⟩
  obtain ⟨z,hz⟩ := isConj_iff.mp (isConj_swap hab hcd)
  rw [←hz,←eq]
  exact Subgroup.Normal.conj_mem inferInstance _ hg _

/-- Every abelian quotient of S₃ factors through its sign. -/
theorem abelian_factors_sign {D : Type*} [CommGroup D] (f : SThree →* D) :
    ∃ u : ℤˣ →* D, f=u.comp sign := by
  have equal : f (swap (1:Fin 3) 2) = f (swap 0 1) :=
    isConj_iff_eq.mp (f.map_isConj (isConj_swap (by decide) (by decide)))
  have sq : f (swap (0:Fin 3) 1)*f (swap 0 1)=1 := by
    rw [←map_mul,swap_mul_self,map_one]
  have ker : (sign : SThree →* ℤˣ).ker ≤ f.ker := by
    intro σ hs
    change sign σ=1 at hs
    change f σ=1
    rcases list_three_permutations σ with rfl|rfl|rfl|rfl|rfl|rfl
    · exact map_one f
    · simp [sign_swap (by decide : (0:Fin 3)≠1)] at hs
    · simp [sign_swap (by decide : (0:Fin 3)≠2)] at hs
    · simp [sign_swap (by decide : (1:Fin 3)≠2)] at hs
    · simpa only [map_mul,equal] using sq
    · simpa only [map_mul,equal] using sq
  let r : SThree →* ℤˣ := sign
  let v : {u : SThree →* D // r.ker ≤ u.ker} := ⟨f,ker⟩
  let hr : Function.Surjective r := sign_surjective (Fin 3)
  exact ⟨r.liftOfSurjective hr v,(r.liftOfRightInverse_comp (Function.surjInv hr)
    (Function.rightInverse_surjInv hr) v).symm⟩

/-- Restriction onto two extensions is jointly onto when the second
restriction maps the first kernel onto the second Galois group. -/
theorem product_surjective_of_kernel {G A B : Type*} [Group G] [Group A] [Group B]
    (r : G →* A) (s : G →* B) (hr : Function.Surjective r) (hk : r.ker.map s=⊤) :
    Function.Surjective (r.prod s) := by
  rintro ⟨a,b⟩
  obtain ⟨g,rfl⟩ := hr a
  have hx : b*(s g)⁻¹ ∈ r.ker.map s := hk ▸ trivial
  obtain ⟨h,hh,he⟩ := hx
  have h1 : r h=1 := hh
  exact ⟨h*g,Prod.ext (by simp [h1]) (by simp [he,mul_assoc])⟩

/-- If the first field has only its first sign as a quadratic quotient,
a second S₃-field with a distinct sign is disjoint from it. -/
theorem disjoint_of_distinct_signs {G A : Type*} [Group G] [Group A]
    (r : G →* A) (s : G →* SThree) (hr : Function.Surjective r) (hs : Function.Surjective s)
    (signA : A →* ℤˣ) (unique : ∀ f : A →* ℤˣ, Function.Surjective f → f=signA)
    (dist : sign.comp s ≠ signA.comp r) : Function.Surjective (r.prod s) := by
  apply product_surjective_of_kernel r s hr
  by_contra proper
  let H := r.ker.map s
  let : H.Normal := Subgroup.Normal.map inferInstance s hs
  have incl := proper_normal_le_sign H proper
  let f := sign.comp s
  have hk : r.ker ≤ f.ker := fun g hg => incl ⟨g,hg,rfl⟩
  let lift := r.liftOfSurjective hr ⟨f,hk⟩
  have hl : lift.comp r=f := r.liftOfRightInverse_comp _ _ _
  have surr : Function.Surjective f := (sign_surjective (Fin 3)).comp hs
  have sl : Function.Surjective lift := by
    intro x
    obtain ⟨g,hg⟩ := surr x
    exact ⟨r g, (DFunLike.congr_fun hl g).trans hg⟩
  exact dist (hl.symm.trans (congrArg (fun z : A →* ℤˣ => z.comp r) (unique lift sl)))

end
end Fpt.JointImage
