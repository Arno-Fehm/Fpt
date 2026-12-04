import Fpt.References.MilneCasselsTate.SelmerRadical
import Fpt.References.PoonenStoll.Primary

/-! A Selmer line only needs the transition from level 2ʳ⁺¹ to level 2ʳ.
Right additivity and the diagonal identity suffice for the evaluation. -/
namespace Fpt.MilneCasselsTate
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]
local notation "A₂" => AddCommGroup.primaryComponent A 2

/-- A nonzero generator of a finite cyclic two-primary group cannot have
a half even in the ambient group: any such half would itself be two-primary. -/
theorem primary_trivial_of_generator_half [Finite A₂]
    (divide : ∀ g : A₂, g ≠ 0 → (∀ u : A₂, ∃ n : ℤ, n • g = u) →
      ∃ d : A, (2:ℕ) • d = g.val)
    (small : Nat.card (torsionTwo A₂) ≤ 2) : Subsingleton A₂ := by
  have primary (u : A₂) : ∃ n : ℕ, (2^n : ℕ) • u = 0 :=
    let ⟨n,h⟩ := u.property; ⟨n, Subtype.ext h⟩
  let : IsAddCyclic A₂ := Fpt.Selmer.cyclic_of_small_two_torsion primary small
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := A₂)
  have half : ∃ d : A, (2:ℕ) • d = g.val := by
    by_cases h : g = 0
    · exact ⟨0, by simp [h]⟩
    · exact divide g h hg
  obtain ⟨d, hd⟩ := half
  obtain ⟨n, hn⟩ := g.property
  let t : A₂ := ⟨d, n+1, by rw [pow_succ, Nat.mul_comm, mul_nsmul, hd, hn]⟩
  have sur : Function.Surjective (nsmulAddMonoidHom (α := A₂) 2) := by
    intro u
    obtain ⟨j, rfl⟩ := hg u
    refine ⟨j • t, ?_⟩
    exact (map_zsmul (nsmulAddMonoidHom (α := A₂) 2) j t).trans
      (congrArg (j • ·) (Subtype.ext hd : (2:ℕ) • t = g))
  apply (subsingleton_iff_forall_eq 0).mpr
  intro u
  apply Fpt.PoonenStoll.twoPrimary_eq_zero_of_divisible
  intro m
  obtain ⟨v, hv⟩ := twoPow_surjective sur m u
  exact ⟨v.val, congrArg Subtype.val hv⟩

theorem primary_trivial_of_single_division [Finite A₂] (row : A₂ → A₂ →+ D)
    (diag : ∀ x, row x x = 0)
    (divide : ∀ x : A₂, (∀ y : A₂, row x y = 0) → ∃ d : A, (2:ℕ) • d = x.val)
    (small : Nat.card (torsionTwo A₂) ≤ 2) : Subsingleton A₂ := by
  apply primary_trivial_of_generator_half _ small
  intro g _ hg
  apply divide g
  intro y
  obtain ⟨n, rfl⟩ := hg y
  rw [map_zsmul, diag, smul_zero]

private theorem small_of_descent {M T H : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup H]
    (S : AddSubgroup H)
    (seq : ∃ δ : modTwo M →+ T, ∃ obs : T →+ (S ⊓ torsionTwo H : AddSubgroup H),
      Function.Injective δ ∧ δ.range = obs.ker ∧ Function.Surjective obs) (size : Nat.card T = 2) :
    Nat.card (torsionTwo (AddCommGroup.primaryComponent S 2)) ≤ 2 := by
  let : Finite T := Nat.finite_of_card_ne_zero (size ▸ (by decide))
  obtain ⟨_, obs, _, _, sur⟩ := seq
  let e := twoPrimaryTorsionEquiv S
  exact (Nat.card_le_card_of_surjective (e.toAddMonoidHom.comp obs)
    (e.surjective.comp sur)).trans_eq size

variable {k : Type} [Field k] [CharP k 3] (a b : RatFunc k)
local notation "δ" => geometricCoboundary (shortModel a b)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

theorem small_two_of_selmer_line (ha : a ≠ 0) (size : Nat.card (selmerGroup a b ha) = 2) :
    Nat.card (torsionTwo (primarySha a b)) ≤ 2 :=
  small_of_descent (M := Points (shortModel a b) (RatFunc k)) (T := selmerGroup a b ha)
    (shaGroup a b) (elliptic_descent_exact a b ha) size

/-- In the order-two Selmer case, the left-kernel inclusion for the sequence
E[2] → E[2ʳ⁺¹] → E[2ʳ] already forces the full two-primary obstruction to vanish. -/
theorem selmer_line_of_single_lift (ha : a ≠ 0) [Finite (primarySha a b)]
    (size : Nat.card (selmerGroup a b ha) = 2)
    (row : primarySha a b → primarySha a b →+ D) (diag : ∀ x, row x x = 0)
    (lift : ∀ (r : ℕ) (u : powerSelmer a b (2^r)),
      (∀ v : powerSelmer a b (2^1), row (primaryTorsor a b r u) (primaryTorsor a b 1 v) = 0) →
        ∃ w : powerSelmer a b (2^r * 2^1), lowerLevel δ (2^1) (2^r) w.val = u.val) :
    Subsingleton (primarySha a b) := by
  apply primary_trivial_of_single_division row diag
  · intro x hx
    obtain ⟨r, u, rfl⟩ := exists_primaryTorsor a b ha x
    have h := lift r u (fun v => hx (primaryTorsor a b 1 v))
    obtain ⟨y, hy⟩ := (powerSelmer_lift_iff a b ha 1 (2^r) u.val).mp h
    exact ⟨y, Subtype.ext hy⟩
  · exact small_two_of_selmer_line a b ha size

end
end Fpt.MilneCasselsTate
