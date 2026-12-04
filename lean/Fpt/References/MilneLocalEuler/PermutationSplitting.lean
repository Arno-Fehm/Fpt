import Fpt.References.MilneLocalEuler.TwoTorsion
import Fpt.References.MilneLocalEuler.ShapiroFunctions
import Mathlib.Algebra.Module.ZMod

/-! For a two-dimensional vector space over the field of two elements, its
three nonzero vectors form a permutation set. Summing the coefficients and
the corresponding vectors splits the permutation module equivariantly. -/

namespace Fpt.MilneLocalEuler
open Shapiro
noncomputable section

variable {G V : Type*} [Group G] [AddCommGroup V]

instance nonzeroPointsAction [DistribMulAction G V] : MulAction G (NonzeroPoints V) where
  smul g x := ⟨g • x.val, fun he => x.property ((MulAction.injective g) (he.trans (smul_zero g).symm))⟩
  one_smul x := Subtype.ext (one_smul _ _)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp] theorem nonzeroPoints_smul_val [DistribMulAction G V] (g : G) (x : NonzeroPoints V) :
    (g • x).val = g • x.val := rfl

instance [TopologicalSpace G] [TopologicalSpace V] [DistribMulAction G V] [ContinuousSMul G V] :
    ContinuousSMul G (NonzeroPoints V) where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Every kernel of doubling has its canonical vector space structure over F₂. -/
instance torsionTwoModule (A : Type*) [AddCommGroup A] : Module (ZMod 2) (Fpt.Kummer.torsionTwo A) :=
  AddCommGroup.zmodModule fun v => Subtype.ext v.property

variable (V) [Module (ZMod 2) V] [Fintype (NonzeroPoints V)]

/-- A function on the nonzero vectors gives its total mass and its vector sum. -/
def permutationProjection : Functions (NonzeroPoints V) →+ ZMod 2 × V where
  toFun f := (∑ x, f x, ∑ x, f x • x.val)
  map_zero' := by
    change (∑ _ : NonzeroPoints V, (0 : ZMod 2), ∑ x : NonzeroPoints V, (0 : ZMod 2) • x.val) = (0,0)
    simp
  map_add' f g := by
    change (∑ x, (f x + g x), ∑ x, (f x + g x) • x.val) = _
    apply Prod.ext
    · exact Finset.sum_add_distrib
    · simp [add_smul, Finset.sum_add_distrib]

open scoped Classical in
private def delta (x : NonzeroPoints V) : Functions (NonzeroPoints V) :=
  fun y => if y = x then 1 else 0

private theorem projection_delta (x : NonzeroPoints V) :
    permutationProjection V (delta V x) = (1, x.val) := by
  classical
  change (∑ y, (if y = x then (1 : ZMod 2) else 0),
    ∑ y, (if y = x then (1 : ZMod 2) else 0) • y.val) = _
  simp [ite_smul]

private theorem projection_surjective (hthree : Nat.card (NonzeroPoints V) = 3) :
    Function.Surjective (permutationProjection V) := by
  classical
  have : Nontrivial (NonzeroPoints V) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (NonzeroPoints V)
  have hn : x.val + y.val ≠ 0 := by
    intro he
    exact hxy (Subtype.ext ((eq_neg_of_add_eq_zero_left he).trans (ZModModule.neg_eq_self _)))
  let z : NonzeroPoints V := ⟨x.val + y.val, hn⟩
  let d := delta V x + delta V y + delta V z
  have hd : permutationProjection V d = (1,0) := by
    simp only [d, map_add, projection_delta, Prod.mk_add_mk]
    exact Prod.ext (show (1 : ZMod 2) + 1 + 1 = 1 from rfl) (ZModModule.add_self (x.val + y.val))
  rintro ⟨a,v⟩
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  by_cases hv : v = 0
  · subst v
    rcases ha with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨d,hd⟩
  · let t : NonzeroPoints V := ⟨v,hv⟩
    rcases ha with rfl | rfl
    · exact ⟨d + delta V t, by rw [map_add, hd, projection_delta]; exact Prod.ext (show (1 : ZMod 2) + 1 = 0 from rfl) (zero_add v)⟩
    · exact ⟨delta V t, projection_delta V t⟩

/-- The permutation representation on the three nonzero vectors is the sum
of a trivial line and the original two-dimensional representation. -/
def permutationSplitting (hthree : Nat.card (NonzeroPoints V) = 3) :
    Functions (NonzeroPoints V) ≃+ ZMod 2 × V := by
  classical
  let : Finite (Functions (NonzeroPoints V)) := inferInstanceAs (Finite (NonzeroPoints V → ZMod 2))
  apply AddEquiv.ofBijective (permutationProjection V)
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨projection_surjective V hthree, ?_⟩
  change Nat.card (NonzeroPoints V → ZMod 2) = Nat.card (ZMod 2 × V)
  rw [Nat.card_fun, Nat.card_prod, ← Nat.card_congr (Equiv.optionSubtypeNe (0 : V)),
    Finite.card_option, hthree, Nat.card_zmod]
  rfl

theorem permutationSplitting_smul [DistribMulAction G V] (hthree : Nat.card (NonzeroPoints V) = 3)
    (g : G) (f : Functions (NonzeroPoints V)) :
    permutationSplitting V hthree (g • f) =
      ((permutationSplitting V hthree f).1, g • (permutationSplitting V hthree f).2) := by
  apply Prod.ext
  · exact Equiv.sum_comp (MulAction.toPerm g⁻¹) f
  · change (∑ x, f (g⁻¹ • x) • x.val) = g • ∑ x, f x • x.val
    rw [Finset.smul_sum]
    apply Fintype.sum_equiv (MulAction.toPerm g⁻¹)
    intro x
    have h := ZMod.map_smul (DistribSMul.toAddMonoidHom V g) (f (g⁻¹ • x)) (g⁻¹ • x).val
    simpa using h.symm

end
end Fpt.MilneLocalEuler
