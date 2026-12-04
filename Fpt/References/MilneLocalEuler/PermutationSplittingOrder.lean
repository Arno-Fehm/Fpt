import Fpt.References.MilneLocalEuler.PermutationSplittingHOne
import Fpt.References.MilneLocalEuler.Shapiro

/-! The local order formula for a rank-two module killed by two, from
Shapiro and the four quadratic characters of each orbit field. -/

namespace Fpt.MilneLocalEuler
open Fpt.Kummer Shapiro MulAction
noncomputable section

variable (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]

/-- Invariant coefficient functions are precisely the functions on orbits. -/
def fixedFunctionsEquiv : (coboundary G (Functions X)).ker ≃+
    (orbitRel.Quotient G X → ZMod 2) where
  toFun f := Quotient.lift f.val fun _ y h => by
    obtain ⟨g,rfl⟩ := h
    simpa only [Shapiro.smul_apply, inv_inv] using
      congrFun ((fixed_iff G (Functions X) f.val).mp f.property g⁻¹) y
  invFun u := ⟨fun x => u ⟦x⟧, (fixed_iff G (Functions X) _).mpr fun g =>
    funext fun x => congrArg u (orbitRel.Quotient.quotient_smul_eq (g := g⁻¹) (a := x))⟩
  left_inv f := rfl
  right_inv u := funext fun q => Quotient.inductionOn q fun _ => rfl
  map_add' f g := funext fun q => Quotient.inductionOn q fun _ => rfl

variable (V : Type*) [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
  [IsTopologicalAddGroup V] [DistribMulAction G V] [ContinuousSMul G V]
  [Module (ZMod 2) V] [Fintype (NonzeroPoints V)]

/-- If the ground field and all the orbit fields have four quadratic
characters, the order of local H¹ is the square of the number of fixed
vectors. This treats the trivial, quadratic, and transitive cases uniformly. -/
theorem hOne_order_of_character_cards
    (hthree : Nat.card (NonzeroPoints V) = 3) (ground : Nat.card (Character G) = 4)
    (stabilizer_cards : ∀ x : NonzeroPoints V, Nat.card (Character (stabilizer G x)) = 4) :
    Finite (continuousHOne G V) ∧ Nat.card (continuousHOne G V) = Nat.card (coboundary G V).ker ^ 2 := by
  let Y := NonzeroPoints V
  let Ω := orbitRel.Quotient G Y
  have localFinite (i : Ω) : Finite (Character (stabilizer G i.out)) :=
    Nat.finite_of_card_ne_zero ((stabilizer_cards i.out) ▸ (by decide : (4 : ℕ) ≠ 0))
  obtain ⟨hfin,hcard⟩ := card_hOne_of_character_cards G Y 4 localFinite (fun i => stabilizer_cards i.out)
  let s := permutationHOneEquiv G V hthree
  let : Finite (continuousHOne G (Functions Y)) := hfin
  have hfinV : Finite (continuousHOne G V) :=
    Finite.of_injective (fun v => s.symm (0,v)) (fun _ _ h => congrArg Prod.snd (s.symm.injective h))
  have h₁ := (Nat.card_congr s.toEquiv).symm.trans hcard
  rw [Nat.card_prod,ground] at h₁
  have h₀ := (Nat.card_congr (permutationFixedEquiv G V hthree).toEquiv).symm.trans
    (Nat.card_congr (fixedFunctionsEquiv G Y).toEquiv)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod] at h₀
  have hpow : 4 ^ Nat.card Ω = (2 ^ Nat.card Ω) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
  change 4 * Nat.card (continuousHOne G V) = 4 ^ Nat.card Ω at h₁
  change 2 * Nat.card (coboundary G V).ker = 2 ^ Nat.card Ω at h₀
  rw [hpow, ← h₀, mul_pow] at h₁
  exact ⟨hfinV, by omega⟩

end
end Fpt.MilneLocalEuler
