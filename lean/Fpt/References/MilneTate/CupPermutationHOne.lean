import Fpt.References.MilneTate.CupPermutation
import Fpt.References.MilneTate.CupCharacters

/-! The two perpendicular permutation summands remain perpendicular for
the continuous cup product, before applying a local invariant. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.PoonenStoll.Connecting
noncomputable section

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
  [DistribMulAction G V] [ContinuousSMul G V]
  [Module (ZMod 2) V] [IsAddKleinFour V] [Fintype (NonzeroPoints V)]

theorem permutationCup_orthogonal (three : Nat.card (NonzeroPoints V) = 3)
    (x y : continuousHOne G (Functions (NonzeroPoints V))) :
    cup11 (permutationDot _) permutationDot_equivariant x y =
      characterCup (permutationHOneEquiv G V three x).1 (permutationHOneEquiv G V three y).1 +
      cup11 (weilTwo V) weilTwo_equivariant (permutationHOneEquiv G V three x).2
        (permutationHOneEquiv G V three y).2 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions (NonzeroPoints V))).range x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions (NonzeroPoints V))).range y
  let e := permutationSplitting V three
  let s := splitCocyclesEquiv e (permutationSplitting_smul V three (G:=G))
  change QuotientAddGroup.mk' _ (cupCocycle (permutationDot _) permutationDot_equivariant z t) =
    QuotientAddGroup.mk' _ (cupCocycle muProduct muProduct_equivariant
      (signCocycle (s z).1.toMul) (signCocycle (s t).1.toMul)) +
    QuotientAddGroup.mk' _ (cupCocycle (weilTwo V) weilTwo_equivariant (s z).2 (s t).2)
  rw [← map_add]
  apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  change signBit (permutationDot _ (z.val g) (g • t.val h)) =
    (e (z.val g)).1 * (e (t.val h)).1 + signBit (weilTwo V (e (z.val g)).2 (g • (e (t.val h)).2))
  rw [permutationDot_orthogonal three, permutationSplitting_smul V three]

/-- In the permutation cohomology, the restriction to the second
summand is exactly the original elliptic two-Weil cup. -/
theorem weilCup_as_permutationCup (three : Nat.card (NonzeroPoints V) = 3) (x y : continuousHOne G V) :
    cup11 (permutationDot _) permutationDot_equivariant ((permutationHOneEquiv G V three).symm (0,x))
      ((permutationHOneEquiv G V three).symm (0,y)) = cup11 (weilTwo V) weilTwo_equivariant x y := by
  rw [permutationCup_orthogonal three, AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  simp

/-- Nondegeneracy of the evaluated permutation cup descends to the
perpendicular two-torsion summand. -/
theorem weilCup_radical_zero_of_permutation (three : Nat.card (NonzeroPoints V) = 3)
    {C : Type*} [AddCommGroup C] (inv : hTwo G MuTwo →+ C)
    (sep : ∀ u : continuousHOne G (Functions (NonzeroPoints V)),
      (∀ v, inv (cup11 (permutationDot _) permutationDot_equivariant u v) = 0) → u = 0)
    (x : continuousHOne G V) (hx : ∀ y, inv (cup11 (weilTwo V) weilTwo_equivariant x y) = 0) : x = 0 := by
  let e := permutationHOneEquiv G V three
  have hz : e.symm (0,x) = 0 := by
    apply sep
    intro v
    rw [permutationCup_orthogonal three]
    change inv (characterCup (e (e.symm (0,x))).1 (e v).1 +
      cup11 (weilTwo V) weilTwo_equivariant (e (e.symm (0,x))).2 (e v).2) = 0
    rw [e.apply_symm_apply,characterCup_zero_left,zero_add,hx]
  exact congrArg Prod.snd ((e.apply_symm_apply (0,x)).symm.trans ((congrArg e hz).trans e.map_zero))

end
end Fpt.MilneTate
